import Lsm.Clock
import Lsm.KeepSmall

/-!
Multi-version concurrency control.

A row is a key plus the version at which it was inserted or deleted. Two rows can only be combined once
both their versions are old enough. We model this with a function `phi e` which maps each row to the
row that it can be combined into at time `e`.

`Mvcc.workload` is a `Workload`, so every theorem about `Workload` also holds for mvcc. `live` is the
number of rows needed to represent the version history.
-/

namespace Lsm

/-- Apply a function to the keys. -/
def Ops.map (f : Nat → Nat) (w : Ops) : Ops := fun t => ⟨f (w t).key, (w t).insert⟩

/-- Apply a function to the keys, and then add up the counts. -/
def getBy (f : Nat → Nat) : Run → Nat → Int
  | [], _ => 0
  | (k', c) :: r, k => (if f k' = k then c else 0) + getBy f r k

/-- Apply a function to the keys, combining rows that now have the same key. -/
def compact (f : Nat → Nat) : Run → Run
  | [] => []
  | (k, c) :: r => merge [(f k, c)] (compact f r)

theorem get_compact (f : Nat → Nat) (r : Run) (k : Nat) : get (compact f r) k = getBy f r k := by
  induction r with
  | nil => rfl
  | cons p r ih => simp [compact, get_merge, getBy, get, ih]

theorem wf_compact (f : Nat → Nat) {r : Run} (h : WF r) : WF (compact f r) := by
  induction h with
  | nil => exact .nil
  | cons h1 _ _ ih => exact (WF.cons h1 (by simp) .nil).merge ih

theorem length_compact (f : Nat → Nat) (r : Run) : (compact f r).length ≤ r.length := by
  induction r with
  | nil => simp [compact]
  | cons p r ih =>
    have := length_merge [(f p.1, p.2)] (compact f r)
    simp only [List.length_cons, List.length_nil] at *
    simp only [compact]; omega

theorem getBy_merge (f : Nat → Nat) (a b : Run) (k : Nat) :
    getBy f (merge a b) k = getBy f a k + getBy f b k := by
  fun_induction merge a b with
  | case1 => simp [getBy]
  | case2 => simp [getBy]
  | case3 ka ca a kb cb b h ih => simp only [getBy] at *; omega
  | case4 ka ca a kb cb b h h' ih => simp only [getBy] at *; omega
  | case5 ka ca a kb cb b h h' h0 ih =>
    have : ka = kb := by omega
    subst this; simp only [getBy] at *; split <;> omega
  | case6 ka ca a kb cb b h h' h0 ih =>
    have : ka = kb := by omega
    subst this; simp only [getBy] at *; split <;> omega

theorem getBy_raw (f : Nat → Nat) (w : Ops) (a l k : Nat) :
    getBy f (raw w a l) k = get (raw (w.map f) a l) k := by
  induction l with
  | zero => rfl
  | succ l ih => simp [raw, getBy_merge, get_merge, ih, Op.run, getBy, get, Ops.map, Op.count]

theorem compact_raw (f : Nat → Nat) (w : Ops) (a l : Nat) :
    compact f (raw w a l) = raw (w.map f) a l :=
  (wf_compact f (wf_raw ..)).ext (wf_raw ..) (fun k => by rw [get_compact, getBy_raw])

structure Mvcc where
  ops : Ops
  /-- At time `e`, row `k` can be combined with any other row `k'` where `phi e k = phi e k'`. -/
  phi : Nat → Nat → Nat
  /-- Once rows have been combined they stay combined. -/
  phi_phi : ∀ d e k, d ≤ e → phi e (phi d k) = phi e k

namespace Mvcc

/-- What the operations look like at time `e`. -/
def seen (m : Mvcc) (e : Nat) : Ops := m.ops.map (m.phi e)

theorem compact_seen (m : Mvcc) {d e : Nat} (h : d ≤ e) (a l : Nat) :
    compact (m.phi e) (raw (m.seen d) a l) = raw (m.seen e) a l := by
  rw [compact_raw]
  congr 1
  funext t
  simp only [seen, Ops.map, m.phi_phi d e _ h]

def workload (m : Mvcc) : Workload where
  run a l := raw (m.seen (a + l)) a l
  merge e r c := merge (compact (m.phi e) r) c
  length_run a l := length_raw ..
  length_one a := by simp [raw, nil_merge, Op.run]
  length_run_live a l := by
    have h1 := length_raw_live (m.seen (a + l)) a l
    have h2 := length_compact (m.phi (a + l)) (raw (m.seen a) 0 a)
    rw [compact_seen m (by omega)] at h2
    simp only [Nat.zero_add]
    omega
  length_merge e r c := by
    have h1 := length_merge (compact (m.phi e) r) c
    have h2 := length_compact (m.phi e) r
    omega
  merge_gap a l g k h := by
    have h' : raw (m.seen (a + l + g + k)) (a + l) g = [] := by
      rw [← compact_seen m (show a + l + g ≤ a + l + g + k by omega), h]; rfl
    rw [compact_seen m (by omega), merge_raw_gap _ _ _ _ _ h']
    simp only [Nat.add_assoc]

theorem slice_eq (m : Mvcc) (a l : Nat) : slice m.workload a l = raw (m.seen (a + l)) a l := rfl

/-! ### Reads -/

/-- `f` defines a query that is allowed at time `e`: it doesn't distinguish between rows that can be
combined. For example, `f` might map each row to its key if its version is at most `v`, and to some
dummy value otherwise. -/
def Query (m : Mvcc) (e : Nat) (f : Nat → Nat) : Prop := ∀ k, f (m.phi e k) = f k

/-- The result of a query over several runs. -/
def lookupBy (f : Nat → Nat) : List Run → Nat → Int
  | [], _ => 0
  | r :: rs, k => getBy f r k + lookupBy f rs k

theorem query_slice (m : Mvcc) {e : Nat} {f : Nat → Nat} (hf : m.Query e f) {a l : Nat}
    (h : a + l ≤ e) (k : Nat) :
    getBy f (slice m.workload a l) k = get (raw (m.ops.map f) a l) k := by
  rw [slice_eq, getBy_raw]
  congr 2
  funext t
  simp only [seen, Ops.map]
  congr 1
  rw [← hf (m.phi (a + l) _), m.phi_phi _ _ _ h, hf]

/-- Reads return the same answer as if we had kept every version. -/
theorem clock_correct (m : Mvcc) (t : Nat) (f : Nat → Nat) (hf : m.Query t f) (k : Nat) :
    lookupBy f (Clock.runs (Clock.state m.workload t)) k = get (raw (m.ops.map f) 0 t) k := by
  suffices ∀ ls i e, e ≤ t → Clock.Inv m.workload t i e ls →
      lookupBy f ls.flatten k = get (raw (m.ops.map f) 0 e) k from
    this _ _ _ (Nat.le_refl _) (Clock.inv_state m.workload t)
  intro ls
  induction ls with
  | nil => intro i e _ h; have h : e = 0 := h; subst h; rfl
  | cons l ls ih =>
    intro i e he h
    match l, h with
    | [], h => exact ih _ _ he h
    | [r], ⟨a, l, _, h2, h3, _, _, _, h⟩ =>
      have := ih _ _ (by omega) h
      have hadd := get_raw_add (m.ops.map f) 0 a l k
      rw [h2, Nat.zero_add] at hadd
      simp only [List.flatten_cons, List.cons_append, List.nil_append, lookupBy]
      rw [h3, query_slice m hf (by omega)]
      omega

/-! ### Lag -/

theorem get_mem {r : Run} (h : WF r) {p : Nat × Int} (hp : p ∈ r) : get r p.1 ≠ 0 := by
  induction h with
  | nil => simp at hp
  | @cons k c r h1 h2 h3 ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [get, get_eq_zero h2, h1]
    · have := h2 p hp
      simp only [get]
      rw [if_neg (by omega)]
      have := ih hp
      omega

/-- Every row in a slice comes from some operation. -/
theorem mem_raw {w : Ops} {a l : Nat} {p : Nat × Int} (hp : p ∈ raw w a l) :
    ∃ s, a ≤ s ∧ s < a + l ∧ (w s).key = p.1 := by
  apply Classical.byContradiction
  intro hc
  apply get_mem (wf_raw ..) hp
  exact get_slice_untouched w a l p.1 (fun s h1 h2 h3 => hc ⟨s, h1, h2, h3⟩)

/-- Some run contains a row that could be combined into row `k` at time `t`. -/
def PresentAt (m : Mvcc) (t : Nat) (rs : List Run) (k : Nat) : Prop :=
  ∃ r ∈ rs, ∃ p ∈ r, m.phi t p.1 = k

/-- Suppose that by time `d` every version of row `k` was old enough to be combined and they all
cancelled out. If the oldest run was written after time `d` then row `k` is gone. -/
theorem gone (m : Mvcc) {d h t k : Nat} (hle : d ≤ h) (h1 : h ≤ t)
    (hold : ∀ s, s < t → m.phi t (m.ops s).key = k → s < d ∧ m.phi d (m.ops s).key = k)
    (hdel : get (slice m.workload 0 d) k = 0) {r : Run}
    (hr : r = slice m.workload 0 h ∨ ∃ b l, h ≤ b ∧ b + l ≤ t ∧ r = slice m.workload b l)
    {p : Nat × Int} (hpr : p ∈ r) (hk : m.phi t p.1 = k) : False := by
  rcases hr with rfl | ⟨b, l, k1, k2, rfl⟩
  · rw [slice_eq, Nat.zero_add] at hpr
    apply get_mem (wf_raw ..) hpr
    obtain ⟨x, rfl⟩ : ∃ x, h = d + x := ⟨h - d, by omega⟩
    rw [get_raw_add]
    have later : get (raw (m.seen (d + x)) (0 + d) x) p.1 = 0 := by
      apply get_slice_untouched
      intro s s1 s2 hs
      have := hold s (by omega) (by
        rw [← hk, ← hs]; simp only [seen, Ops.map]; rw [m.phi_phi _ _ _ h1])
      omega
    have earlier : get (raw (m.seen (d + x)) 0 d) p.1 = 0 := by
      rw [← compact_seen m (show d ≤ d + x by omega)]
      apply Decidable.byContradiction
      intro hne
      have : ∀ r : Run, (∀ q ∈ r, m.phi (d + x) q.1 ≠ p.1) → getBy (m.phi (d + x)) r p.1 = 0 := by
        intro r
        induction r with
        | nil => intro _; rfl
        | cons q r ih =>
          intro hq
          have h1 := hq q List.mem_cons_self
          have h2 := ih (fun y hy => hq y (List.mem_cons_of_mem _ hy))
          simp [getBy, h1, h2]
      apply hne
      rw [get_compact]
      apply this
      intro q hq hqp
      obtain ⟨s, s1, s2, hs⟩ := mem_raw hq
      simp only [seen, Ops.map] at hs
      have hkey : m.phi t (m.ops s).key = k := by
        rw [← hk, ← hqp, ← hs, m.phi_phi _ _ _ (show d ≤ d + x by omega), m.phi_phi _ _ _ h1]
      have hq2 := (hold s (by omega) hkey).2
      have hg := get_mem (wf_raw ..) hq
      rw [← hs, hq2] at hg
      rw [slice_eq, Nat.zero_add] at hdel
      exact hg hdel
    omega
  · rw [slice_eq] at hpr
    obtain ⟨s, s1, s2, hs⟩ := mem_raw hpr
    simp only [seen, Ops.map] at hs
    have := hold s (by omega) (by rw [← hk, ← hs, m.phi_phi _ _ _ k2])
    omega

/-- In algorithm 3, suppose that by time `d` every version of row `k` was old enough to be combined
and they all cancelled out. If any version is still in storage then the last full merge was before
time `d`, and was at most `2n` operations ago, where `n` is the number of rows in the version history
at the time of that merge. -/
theorem clock_lag (m : Mvcc) (d t k : Nat)
    (hold : ∀ s, s < t → m.phi t (m.ops s).key = k → s < d ∧ m.phi d (m.ops s).key = k)
    (hdel : get (slice m.workload 0 d) k = 0)
    (hp : m.PresentAt t (Clock.runs (Clock.state m.workload t)) k) :
    ∃ h, h < d ∧ t ≤ h + 2 * live m.workload h := by
  obtain ⟨r, hr, p, hpr, hk⟩ := hp
  by_cases ht : t = 0
  · subst ht; simp [Clock.runs, Clock.state] at hr
  · obtain ⟨h, h1, h2, -, -, h5, -⟩ := Clock.oldest (Clock.inv_state m.workload t) (by omega)
    have := Clock.level_bound (live m.workload h)
    refine ⟨h, ?_, by omega⟩
    apply Nat.lt_of_not_le
    intro hle
    exact gone m hle h1 hold hdel (h5 r hr) hpr hk

/-- In algorithm 1, suppose that by time `d` every version of row `k` was old enough to be combined
and they all cancelled out. Then by time `2d` they have all been removed from storage. -/
theorem runCount_lag (m : Mvcc) (d t k : Nat) (hd : 0 < d)
    (hold : ∀ s, s < t → m.phi t (m.ops s).key = k → s < d ∧ m.phi d (m.ops s).key = k)
    (hdel : get (slice m.workload 0 d) k = 0) (ht : 2 * d ≤ t) :
    ¬ m.PresentAt t (RunCount.runs (RunCount.state m.workload t)) k := by
  rintro ⟨r, hr, p, hpr, hk⟩
  have h1 : 2 ^ t.log2 ≤ t := Nat.log2_self_le (by omega)
  have h2 : t < 2 ^ (t.log2 + 1) := Nat.lt_log2_self
  have h3 := two_pow_succ t.log2
  have h5 := (RunCount.largest (i := 0) t.log2 (RunCount.inv_state m.workload t)
    (by simpa using h1) (by simpa using h2)).2 r hr
  rw [Nat.zero_add] at h5
  exact gone m (by omega) h1 hold hdel h5 hpr hk

/-! ### Keeping the last `H` versions -/

/-- There are `K` distinct rows. Row `k < K` at version `v` is encoded as `k + K * (v + 1)`.
When a row is at most `horizon` it is replaced by `k`, so that it can be combined with other versions
of the same row. -/
def forget (K horizon k : Nat) : Nat := if k / K ≤ horizon then k % K else k

theorem forget_forget (K a b k : Nat) (hK : 0 < K) (h : a ≤ b) :
    forget K b (forget K a k) = forget K b k := by
  unfold forget
  by_cases h1 : k / K ≤ a
  · rw [if_pos h1, if_pos (show k / K ≤ b by omega), Nat.div_eq_of_lt (Nat.mod_lt _ hK),
      if_pos (by omega), Nat.mod_mod]
  · rw [if_neg h1]

/-- Operation `t` happens at version `ver t`. We keep any version that is at most `H` behind the
latest version. -/
def keepLast (K H : Nat) (hK : 0 < K) (ver : Nat → Nat) (hver : ∀ s t, s ≤ t → ver s ≤ ver t)
    (ops : Ops) : Mvcc where
  ops t := ⟨(ops t).key + K * (ver t + 1), (ops t).insert⟩
  phi e := forget K (ver (e - 1) - H)
  phi_phi d e k h := forget_forget K _ _ k hK (by
    have := hver (d - 1) (e - 1) (by omega); omega)

/-! ### The lag bound for algorithm 1 is tight -/

theorem mem_of_get {r : Run} {k : Nat} (h : get r k ≠ 0) : ∃ p ∈ r, p.1 = k := by
  induction r with
  | nil => exact absurd rfl h
  | cons p r ih =>
    by_cases hp : p.1 = k
    · exact ⟨p, List.mem_cons_self, hp⟩
    · simp only [get, if_neg hp] at h
      obtain ⟨q, hq, hk⟩ := ih (by omega)
      exact ⟨q, List.mem_cons_of_mem _ hq, hk⟩

/-- Insert key 0. Then insert key 1 over and over, except that at time `D` we delete key 0. -/
def lagOps (D : Nat) : Ops := fun t => if t = 0 then ⟨0, true⟩ else if t = D then ⟨0, false⟩ else ⟨1, true⟩

/-- Run `lagOps` with one version per operation, keeping the last `H` versions. -/
def lagMvcc (D H : Nat) : Mvcc := keepLast 2 H (by omega) id (fun _ _ h => h) (lagOps D)

theorem lagOps_key (D s : Nat) : (lagOps D s).key = if s = 0 ∨ s = D then 0 else 1 := by
  unfold lagOps
  by_cases h0 : s = 0
  · simp [h0]
  · by_cases hD : s = D
    · subst hD; simp [h0]
    · simp [h0, hD]

theorem lagMvcc_phi (D H e s : Nat) : (lagMvcc D H).phi e ((lagMvcc D H).ops s).key =
    if s + 2 + H ≤ e then (lagOps D s).key else (lagOps D s).key + 2 * (s + 1) := by
  have hk : (lagOps D s).key ≤ 1 := by rw [lagOps_key]; split <;> omega
  simp only [lagMvcc, keepLast, forget, id]
  by_cases h : s + 2 + H ≤ e
  · rw [if_pos h, if_pos (by omega)]; omega
  · rw [if_neg h, if_neg (by omega)]

/-- In algorithm 1, there is a workload where a key is deleted at time `2^j` and is no longer needed
from time `d = 2^j + H + 2`, but stays in storage until time `2^(j+1)`. -/
theorem runCount_lag_tight (j H t : Nat) (h1 : 2 ^ j + H + 2 ≤ t) (h2 : t < 2 ^ (j + 1)) :
    let m := lagMvcc (2 ^ j) H
    let d := 2 ^ j + H + 2
    (∀ s, s < t → m.phi t (m.ops s).key = 0 → s < d ∧ m.phi d (m.ops s).key = 0) ∧
    get (slice m.workload 0 d) 0 = 0 ∧
    m.PresentAt t (RunCount.runs (RunCount.state m.workload t)) 0 := by
  intro m d
  have hpos := Nat.two_pow_pos j
  have hphi : ∀ e s, (m.seen e s).key =
      if s + 2 + H ≤ e then (lagOps (2 ^ j) s).key else (lagOps (2 ^ j) s).key + 2 * (s + 1) :=
    fun e s => lagMvcc_phi (2 ^ j) H e s
  have hins : ∀ e s, (m.seen e s).insert = (lagOps (2 ^ j) s).insert := fun _ _ => rfl
  have hone : ∀ (w : Ops) a k, get (raw w a 1) k = if (w a).key = k then (w a).count else 0 := by
    intro w a k; simp [raw, nil_merge, Op.run, get]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs hk
    have hk : (m.seen t s).key = 0 := hk
    have hg : (m.seen d s).key = 0 ∧ s < d := by
      rw [hphi] at hk ⊢
      rw [lagOps_key] at hk ⊢
      by_cases hs0 : s = 0 ∨ s = 2 ^ j
      · rw [if_pos hs0, if_pos (by omega)]; exact ⟨rfl, by omega⟩
      · rw [if_neg hs0] at hk; split at hk <;> omega
    exact ⟨hg.2, hg.1⟩
  · rw [slice_eq, Nat.zero_add, show d = 1 + (2 ^ j - 1) + 1 + (H + 1) by omega, get_raw_add,
      get_raw_add, get_raw_add]
    generalize hD : 1 + (2 ^ j - 1) + 1 + (H + 1) = D
    have u : ∀ s, s ≠ 0 → s ≠ 2 ^ j → (m.seen D s).key ≠ 0 := by
      intro s g1 g2
      rw [hphi, lagOps_key, if_neg (show ¬ (s = 0 ∨ s = 2 ^ j) by omega)]; split <;> omega
    have u1 : get (raw (m.seen D) (0 + 1) (2 ^ j - 1)) 0 = 0 := by
      apply get_slice_untouched
      intro s g1 g2
      exact u s (by omega) (by omega)
    have u2 : get (raw (m.seen D) (0 + (1 + (2 ^ j - 1) + 1)) (H + 1)) 0 = 0 := by
      refine get_slice_untouched (m.seen D) (0 + (1 + (2 ^ j - 1) + 1)) (H + 1) 0 ?_
      intro s g1 g2
      exact u s (by omega) (by omega)
    have e1 : 0 + (1 + (2 ^ j - 1)) = 2 ^ j := by omega
    rw [u1, u2, hone, hone, e1]
    rw [if_pos (by rw [hphi, lagOps_key, if_pos (by omega)]; simp),
      if_pos (by rw [hphi, lagOps_key, if_pos (by omega)]; simp)]
    simp only [Op.count, hins]
    have : (lagOps (2 ^ j) 0).insert = true := by simp [lagOps]
    have : (lagOps (2 ^ j) (2 ^ j)).insert = false := by
      have hne : 2 ^ j ≠ 0 := by omega
      simp [lagOps, hne]
    simp [*]
  · have hmem := (RunCount.largest (i := 0) j (RunCount.inv_state m.workload t)
      (by simp; omega) (by simpa using h2)).1
    rw [Nat.zero_add] at hmem
    have hget : get (slice m.workload 0 (2 ^ j)) (m.seen (2 ^ j) 0).key ≠ 0 := by
      rw [slice_eq, Nat.zero_add]
      have hr : get (raw (m.seen (2 ^ j)) 0 (1 + (2 ^ j - 1))) (m.seen (2 ^ j) 0).key = 1 := by
        have u1 : get (raw (m.seen (2 ^ j)) (0 + 1) (2 ^ j - 1)) (m.seen (2 ^ j) 0).key = 0 := by
          refine get_slice_untouched _ _ _ _ ?_
          intro s g1 g2
          rw [hphi, hphi, lagOps_key, lagOps_key, if_neg (show ¬ (s = 0 ∨ s = 2 ^ j) by omega),
            if_pos (show (0 = 0 ∨ 0 = 2 ^ j) by omega)]
          split <;> split <;> omega
        rw [get_raw_add, u1, hone, if_pos rfl]
        simp [Op.count, hins, lagOps]
      rw [show 1 + (2 ^ j - 1) = 2 ^ j by omega] at hr
      omega
    obtain ⟨p, hp, hk⟩ := mem_of_get hget
    refine ⟨_, hmem, p, hp, ?_⟩
    have : m.phi t (m.seen (2 ^ j) 0).key = (m.seen t 0).key := m.phi_phi _ _ _ (by omega)
    rw [hk, this, hphi, lagOps_key, if_pos (by omega)]; simp

/-! ### `KeepSmall` can get stuck without shrinking the collection -/

theorem length_le_two {r : Run} (h : WF r) (x y : Nat) (hr : ∀ p ∈ r, p.1 = x ∨ p.1 = y) :
    r.length ≤ 2 := by
  match r, h with
  | [], _ => simp
  | [_], _ => simp
  | [_, _], _ => simp
  | a :: b :: c :: r, h =>
    exfalso
    cases h with | cons _ ha h =>
    cases h with | cons _ hb h =>
    have h1 := ha _ List.mem_cons_self
    have h2 := hb _ List.mem_cons_self
    have g1 := hr _ List.mem_cons_self
    have g2 := hr _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have g3 := hr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only at h1 h2 g1 g2 g3
    omega

theorem get_raw_consecutive (w : Ops) (a l k0 : Nat) (b : Bool)
    (h : ∀ i, i < l → w (a + i) = ⟨k0 + i, b⟩) (k : Nat) :
    get (raw w a l) k = if k0 ≤ k ∧ k < k0 + l then (Op.count ⟨0, b⟩) else 0 :=
  get_slice_consecutive w a l k0 b h k

/-- There are `B` keys and each key has two possible values. Row `k + B * x` means that key `k` has
value `x`. Each update deletes the row for the current value and inserts the row for the other value.

Version `0` inserts all the keys. Versions `1` to `R` each update every key. Later versions each
update only key `0`. -/
def burstVer (B R t : Nat) : Nat :=
  if t < B then 0
  else if t < B + 2 * B * R then 1 + (t - B) / (2 * B)
  else R + 1 + (t - (B + 2 * B * R)) / 2

def burstRow (B R t : Nat) : Nat :=
  if t < B then B + t
  else if t < B + 2 * B * R then (t - B) % (2 * B)
  else B * ((t - (B + 2 * B * R)) % 2)

/-- Rows with value `0` are inserted by odd versions and deleted by even versions. Rows with value `1`
are the other way around. -/
def burstOps (B R : Nat) : Ops := fun t =>
  ⟨burstRow B R t, (decide (burstRow B R t < B)) == (decide (burstVer B R t % 2 = 1))⟩

theorem burstVer_mono (B R s t : Nat) (h : s ≤ t) : burstVer B R s ≤ burstVer B R t := by
  have hd : (s - B) / (2 * B) ≤ (t - B) / (2 * B) := Nat.div_le_div_right (by omega)
  have hR : s < B + 2 * B * R → (s - B) / (2 * B) < R ∨ s < B := by
    intro hs
    by_cases hB : s < B
    · exact .inr hB
    · left
      apply Nat.div_lt_of_lt_mul
      omega
  unfold burstVer
  generalize (s - B) / (2 * B) = x at *
  generalize (t - B) / (2 * B) = y at *
  split <;> split <;> (try split) <;> (try split) <;> omega

def burst (B R H : Nat) (hB : 0 < B) : Mvcc :=
  keepLast (2 * B) H (by omega) (burstVer B R) (burstVer_mono B R) (burstOps B R)

/-- Every key has exactly one value after each version of the burst, and after each later version. -/
theorem burst_keys (B R H : Nat) (hB : 0 < B) (k : Nat) :
    (∀ v, v ≤ R → get (raw ((burst B R H hB).ops.map (· % B)) 0 (B + 2 * B * v)) k =
      if k < B then 1 else 0) ∧
    (∀ u, get (raw ((burst B R H hB).ops.map (· % B)) 0 (B + 2 * B * R + 2 * u)) k =
      if k < B then 1 else 0) := by
  have hkey : ∀ t, ((burst B R H hB).ops.map (· % B) t).key = burstRow B R t % B := by
    intro t
    simp only [burst, keepLast, Ops.map, burstOps]
    rw [show 2 * B * (burstVer B R t + 1) = B * (2 * (burstVer B R t + 1)) by
      rw [Nat.mul_comm 2 B, Nat.mul_assoc], Nat.add_mul_mod_self_left]
  have hins : ∀ t, ((burst B R H hB).ops.map (· % B) t).insert =
      ((decide (burstRow B R t < B)) == (decide (burstVer B R t % 2 = 1))) := fun t => rfl
  have hext : ∀ t k b, ((burst B R H hB).ops.map (· % B) t).key = k →
      ((burst B R H hB).ops.map (· % B) t).insert = b →
      (burst B R H hB).ops.map (· % B) t = ⟨k, b⟩ := by
    intro t k b h1 h2; rw [← h1, ← h2]
  have first : ∀ v, v ≤ R → get (raw ((burst B R H hB).ops.map (· % B)) 0 (B + 2 * B * v)) k =
      if k < B then 1 else 0 := by
    intro v hv
    induction v with
    | zero =>
      have := get_raw_consecutive ((burst B R H hB).ops.map (· % B)) 0 B 0 true (by
        intro i hi
        have hrow : burstRow B R (0 + i) = B + i := by unfold burstRow; rw [if_pos (by omega)]; omega
        apply hext
        · rw [hkey, hrow, Nat.add_mod_left, Nat.mod_eq_of_lt hi]; omega
        · have hver : burstVer B R (0 + i) = 0 := by unfold burstVer; rw [if_pos (by omega)]
          rw [hins, hrow, hver]; simp) k
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_le, Nat.zero_add, true_and] at this ⊢
      rw [this]
      simp [Op.count]
    | succ v ih =>
      have hvR : 2 * B * (v + 1) ≤ 2 * B * R := Nat.mul_le_mul_left _ hv
      rw [Nat.mul_add] at hvR
      rw [show B + 2 * B * (v + 1) = B + 2 * B * v + (B + B) by rw [Nat.mul_add]; omega,
        get_raw_add, ih (by omega), get_raw_add]
      have hrow : ∀ o, o < 2 * B → burstRow B R (B + 2 * B * v + o) = o := by
        intro o ho
        unfold burstRow
        rw [if_neg (by omega), if_pos (by omega),
          show B + 2 * B * v + o - B = 2 * B * v + o by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt ho]
      have hver : ∀ o, o < 2 * B → burstVer B R (B + 2 * B * v + o) = 1 + v := by
        intro o ho
        unfold burstVer
        rw [if_neg (by omega), if_pos (by omega),
          show B + 2 * B * v + o - B = 2 * B * v + o by omega, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt ho]
        omega
      have g1 := get_raw_consecutive ((burst B R H hB).ops.map (· % B)) (0 + (B + 2 * B * v)) B 0
        (decide ((1 + v) % 2 = 1)) (by
          intro i hi
          rw [Nat.zero_add]
          apply hext
          · rw [hkey, hrow i (by omega), Nat.mod_eq_of_lt hi]; omega
          · rw [hins, hrow i (by omega), hver i (by omega)]; simp [hi]) k
      have g2 := get_raw_consecutive ((burst B R H hB).ops.map (· % B))
        (0 + (B + 2 * B * v) + B) B 0 (!decide ((1 + v) % 2 = 1)) (by
          intro i hi
          rw [Nat.zero_add, Nat.add_assoc _ B i]
          apply hext
          · rw [hkey, hrow (B + i) (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hi]; omega
          · rw [hins, hrow (B + i) (by omega), hver (B + i) (by omega),
              decide_eq_false (show ¬ B + i < B by omega)]
            generalize decide ((1 + v) % 2 = 1) = x
            cases x <;> rfl) k
      rw [g1, g2]
      generalize decide ((1 + v) % 2 = 1) = b
      cases b <;> simp only [Op.count] <;> grind
  refine ⟨first, ?_⟩
  intro u
  induction u with
  | zero => exact first R (Nat.le_refl _)
  | succ u ih =>
    rw [show B + 2 * B * R + 2 * (u + 1) = B + 2 * B * R + 2 * u + (1 + 1) by omega, get_raw_add, ih,
      get_raw_add]
    have h1 : ((burst B R H hB).ops.map (· % B) (B + 2 * B * R + 2 * u)) =
        ⟨0, decide ((R + 1 + u) % 2 = 1)⟩ := by
      have hrow : burstRow B R (B + 2 * B * R + 2 * u) = 0 := by
        unfold burstRow
        rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]; simp
      have hver : burstVer B R (B + 2 * B * R + 2 * u) = R + 1 + u := by
        unfold burstVer
        rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]; omega
      apply hext
      · rw [hkey, hrow]; simp
      · rw [hins, hrow, hver]; simp [hB]
    have h2 : ((burst B R H hB).ops.map (· % B) (B + 2 * B * R + 2 * u + 1)) =
        ⟨0, !decide ((R + 1 + u) % 2 = 1)⟩ := by
      have hrow : burstRow B R (B + 2 * B * R + 2 * u + 1) = B := by
        unfold burstRow
        rw [if_neg (by omega), if_neg (by omega), Nat.add_assoc _ (2 * u), Nat.add_sub_cancel_left,
          show (2 * u + 1) % 2 = 1 by omega, Nat.mul_one]
      have hver : burstVer B R (B + 2 * B * R + 2 * u + 1) = R + 1 + u := by
        unfold burstVer
        rw [if_neg (by omega), if_neg (by omega), Nat.add_assoc _ (2 * u), Nat.add_sub_cancel_left]
        omega
      apply hext
      · rw [hkey, hrow]; simp
      · rw [hins, hrow, hver]; simp
    simp only [raw, nil_merge, Nat.zero_add, Nat.add_zero, h1, h2, Op.run, get, Op.count]
    generalize decide ((R + 1 + u) % 2 = 1) = b
    cases b <;> grind

theorem burst_key (B R H : Nat) (hB : 0 < B) (t : Nat) :
    ((burst B R H hB).ops t).key = burstRow B R t + 2 * B * (burstVer B R t + 1) := rfl

/-- During the burst, all the rows are distinct. -/
theorem burst_distinct (B R H : Nat) (hB : 0 < B) (t : Nat) (ht : t < B + 2 * B * R) :
    ((burst B R H hB).ops t).key = 3 * B + t := by
  rw [burst_key]
  unfold burstRow burstVer
  by_cases h : t < B
  · rw [if_pos h, if_pos h]; omega
  · rw [if_neg h, if_neg h, if_pos ht, if_pos ht]
    have := Nat.div_add_mod (t - B) (2 * B)
    rw [show 2 * B * (1 + (t - B) / (2 * B) + 1) = 2 * B * ((t - B) / (2 * B)) + 4 * B by
      rw [Nat.mul_add, Nat.mul_add]; omega]
    omega

theorem burstRow_lt (B R t : Nat) (hB : 0 < B) : burstRow B R t < 2 * B := by
  unfold burstRow
  split
  · omega
  · split
    · exact Nat.mod_lt _ (by omega)
    · rcases Nat.mod_two_eq_zero_or_one (t - (B + 2 * B * R)) with h | h <;> rw [h] <;> omega

/-- Old rows are forgotten. -/
theorem burst_forget (B R H : Nat) (hB : 0 < B) (e t : Nat)
    (h : burstVer B R t + 1 ≤ burstVer B R (e - 1) - H) :
    (burst B R H hB).phi e ((burst B R H hB).ops t).key = burstRow B R t := by
  have hr := burstRow_lt B R t hB
  rw [burst_key]
  show forget (2 * B) (burstVer B R (e - 1) - H) _ = _
  unfold forget
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, if_pos (by omega),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem burst_full (B R H : Nat) (hB : 0 < B) (hR : R ≤ H) :
    Full (burst B R H hB).workload (B + 2 * B * R) := by
  intro i b _ hb
  rw [slice_eq]
  apply length_consecutive _ _ _ (3 * B + b)
  intro x hx
  have hkey := burst_distinct B R H hB (b + x) (by omega)
  have hpos := Nat.two_pow_pos i
  have hver : burstVer B R (b + 2 ^ i - 1) ≤ R := by
    unfold burstVer
    split
    · omega
    · rw [if_pos (by omega)]
      have : (b + 2 ^ i - 1 - B) / (2 * B) < R := Nat.div_lt_of_lt_mul (by omega)
      omega
  simp only [seen, Ops.map, hkey]
  show forget (2 * B) (burstVer B R (b + 2 ^ i - 1) - H) _ = _
  rw [show burstVer B R (b + 2 ^ i - 1) - H = 0 by omega]
  unfold forget
  have : ¬ (3 * B + (b + x)) / (2 * B) ≤ 0 := by
    have : 1 ≤ (3 * B + (b + x)) / (2 * B) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    omega
  rw [if_neg this]; omega

/-- All but the last `2H+2` operations after the burst are old. -/
theorem burst_old (B R H s e : Nat) (h0 : B + 2 * B * R ≤ s) (h : s + (2 * H + 2) < e) :
    burstVer B R s + 1 ≤ burstVer B R (e - 1) - H := by
  unfold burstVer
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  omega

/-- After the burst, slices are small. -/
theorem burst_small (B R H : Nat) (hB : 0 < B) (a t : Nat) (ha : B + 2 * B * R ≤ a) (hat : a < t) :
    (slice (burst B R H hB).workload a (t - a)).length ≤ 2 * H + 4 := by
  rw [slice_eq, show a + (t - a) = t by omega]
  by_cases h : t - a ≤ 2 * H + 2
  · have := length_raw ((burst B R H hB).seen t) a (t - a); omega
  · obtain ⟨o, ho⟩ : ∃ o, t - a = o + (2 * H + 2) := ⟨t - a - (2 * H + 2), by omega⟩
    rw [ho, ← merge_raw]
    have h1 := length_merge (raw ((burst B R H hB).seen t) a o)
      (raw ((burst B R H hB).seen t) (a + o) (2 * H + 2))
    have h2 := length_raw ((burst B R H hB).seen t) (a + o) (2 * H + 2)
    have h3 : (raw ((burst B R H hB).seen t) a o).length ≤ 2 := by
      apply length_le_two (wf_raw ..) 0 B
      intro p hp
      obtain ⟨s, s1, s2, hs⟩ := mem_raw hp
      rw [← hs]
      simp only [seen, Ops.map]
      rw [burst_forget B R H hB t s (burst_old B R H s t (by omega) (by omega))]
      unfold burstRow
      rw [if_neg (by omega), if_neg (by omega)]
      rcases Nat.mod_two_eq_zero_or_one (s - (B + 2 * B * R)) with h | h <;> rw [h] <;> simp
    omega

/-- Eventually, the version history is small. -/
theorem burst_live (B R H : Nat) (hB : 0 < B) (t : Nat) (ht : B + 2 * B * R + 2 * H + 3 ≤ t) :
    live (burst B R H hB).workload t ≤ 2 * B + 2 * H + 2 := by
  rw [live, slice_eq, Nat.zero_add]
  obtain ⟨o, rfl⟩ : ∃ o, t = o + (2 * H + 2) := ⟨t - (2 * H + 2), by omega⟩
  generalize he : o + (2 * H + 2) = e at *
  have hsplit := merge_raw ((burst B R H hB).seen e) 0 o (2 * H + 2)
  rw [he] at hsplit
  rw [← hsplit]
  have h1 := length_merge (raw ((burst B R H hB).seen e) 0 o)
    (raw ((burst B R H hB).seen e) (0 + o) (2 * H + 2))
  have h2 := length_raw ((burst B R H hB).seen e) (0 + o) (2 * H + 2)
  have h3 : (raw ((burst B R H hB).seen e) 0 o).length ≤ 2 * B := by
    apply length_le (wf_raw ..) 0
    intro k hk
    refine ⟨by omega, ?_⟩
    apply Nat.lt_of_not_le
    intro hle
    apply hk
    apply get_slice_untouched
    intro s _ hs
    have hold : burstVer B R s + 1 ≤ burstVer B R (e - 1) - H := by
      by_cases hs0 : B + 2 * B * R ≤ s
      · exact burst_old B R H s e hs0 (by omega)
      · have hv := burstVer_mono B R s (B + 2 * B * R) (by omega)
        have hlast : burstVer B R s ≤ R := by
          unfold burstVer
          split
          · omega
          · rw [if_pos (by omega)]
            have : (s - B) / (2 * B) < R := Nat.div_lt_of_lt_mul (by omega)
            omega
        have : R + 1 ≤ burstVer B R (e - 1) - H := by
          unfold burstVer
          rw [if_neg (by omega), if_neg (by omega)]
          omega
        omega
    simp only [seen, Ops.map]
    rw [burst_forget B R H hB e s hold]
    have := burstRow_lt B R s hB
    omega
  omega

/-- `KeepSmall` can get stuck without shrinking the collection. There are always `B` live keys
(see `burst_keys`), and eventually we only need `2B + 2H + 2` rows to represent the version history
(see `burst_live`), but we store at least `(2R + 1) * B` rows forever. -/
theorem keepSmall_stuck (b R H p : Nat) (hR : R ≤ H) (hp : 2 * H + 4 ≤ 2 ^ p) (hb : p + 1 ≤ b) (d : Nat) :
    let w := (burst (2 ^ b) R H (Nat.two_pow_pos b)).workload
    let t0 := 2 ^ b + 2 * 2 ^ b * R
    t0 ≤ space (KeepSmall.runs (KeepSmall.state w (t0 + d))) := by
  intro w t0
  have hpos := Nat.two_pow_pos b
  have hfull : Full w t0 := burst_full (2 ^ b) R H hpos hR
  have hinv := RunCount.inv_state w t0
  have hspace := RunCount.space_full hfull hinv (Nat.le_refl _)
  have hdvd : 2 ^ (0 + (p + 1)) ∣ t0 := by
    have h1 : 2 ^ (0 + (p + 1)) ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
    exact Nat.dvd_trans h1 ⟨1 + 2 * R, by
      show 2 ^ b + 2 * 2 ^ b * R = _
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 (2 ^ b), Nat.mul_assoc]⟩
  obtain ⟨rest, hrest⟩ := RunCount.low_none (p + 1) hinv hdvd (by show 0 < 2 ^ b + _; omega)
  have hkeep := (KeepSmall.same_state hfull (Nat.le_refl t0)).1
  rw [hrest] at hkeep hspace
  obtain ⟨lo, hlo, -⟩ := KeepSmall.absorb w t0 p rest hkeep (by
    intro a t h1 h2
    exact Nat.le_trans (burst_small (2 ^ b) R H hpos a t h1 h2) hp) d
  have hnone : ∀ n, (List.replicate n (none : Option Run) ++ rest).filterMap id =
      rest.filterMap id := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ]
  rw [hnone] at hspace
  rw [KeepSmall.runs, hlo, List.filterMap_append, space_append]
  omega

end Mvcc

end Lsm

/-!
Definitions shared by all the lsms.

A run is an array of (key, count) pairs, sorted by key, with no zero counts.
A workload is an infinite stream of operations, one per unit of time.
`slice w a l` is what you get from merging the `l` operations starting at time `a`.
Every run in every lsm turns out to be a slice, which is what makes the proofs easy.

To support mvcc, the result of a merge is allowed to depend on the time that the merge happens.
`Workload` contains everything that we need to know about merging. Most of the upper bounds are proved
for every `Workload`. Any stream of operations `Ops` without mvcc is also a `Workload` (see `plain`).
See `Mvcc` for workloads with mvcc.
-/

namespace Lsm

abbrev Run := List (Nat × Int)

structure Op where
  key : Nat
  insert : Bool

def Op.count (op : Op) : Int := if op.insert then 1 else -1

def Op.run (op : Op) : Run := [(op.key, op.count)]

abbrev Ops := Nat → Op

/-- Merge two sorted runs, adding counts and dropping zeros. -/
def merge : Run → Run → Run
  | [], b => b
  | a, [] => a
  | (ka, ca) :: a, (kb, cb) :: b =>
    if ka < kb then (ka, ca) :: merge a ((kb, cb) :: b)
    else if kb < ka then (kb, cb) :: merge ((ka, ca) :: a) b
    else if ca + cb = 0 then merge a b
    else (ka, ca + cb) :: merge a b
termination_by a b => a.length + b.length

/-- The count of key `k` in a run. -/
def get : Run → Nat → Int
  | [], _ => 0
  | (k', c) :: r, k => (if k' = k then c else 0) + get r k

/-- Merge `c` with all the runs in `l`. -/
def mergeAll (mg : Run → Run → Run) (l : List Run) (c : Run) : Run := l.foldl (fun c r => mg r c) c

/-- The result of merging operations `a, a+1, .., a+l-1`. -/
def raw (w : Ops) (a : Nat) : Nat → Run
  | 0 => []
  | l + 1 => merge (raw w a l) (w (a + l)).run

/-- Total entries in a list of runs. -/
def space : List Run → Nat
  | [] => 0
  | r :: rs => r.length + space rs

/-- What a reader sees for key `k`. -/
def lookup : List Run → Nat → Int
  | [], _ => 0
  | r :: rs, k => get r k + lookup rs k

/-- How many keys we look at to read a single key, using a binary search of every run. -/
def lookupCost : List Run → Nat
  | [] => 0
  | r :: rs => r.length.log2 + 1 + lookupCost rs

/-- Key `k` is still physically present in some run. -/
def Present (rs : List Run) (k : Nat) : Prop := ∃ r ∈ rs, get r k ≠ 0

/-! ### Merging -/

inductive WF : Run → Prop
  | nil : WF []
  | cons {k c r} : c ≠ 0 → (∀ p ∈ r, k < p.1) → WF r → WF ((k, c) :: r)

theorem merge_nil (a : Run) : merge a [] = a := by
  cases a <;> simp [merge]

theorem nil_merge (a : Run) : merge [] a = a := by simp [merge]

theorem get_merge (a b : Run) (k : Nat) : get (merge a b) k = get a k + get b k := by
  fun_induction merge a b with
  | case1 => simp [get]
  | case2 => simp [get]
  | case3 ka ca a kb cb b h ih => simp only [get] at *; omega
  | case4 ka ca a kb cb b h h' ih => simp only [get] at *; omega
  | case5 ka ca a kb cb b h h' h0 ih =>
    have : ka = kb := by omega
    subst this; simp only [get] at *; split <;> omega
  | case6 ka ca a kb cb b h h' h0 ih =>
    have : ka = kb := by omega
    subst this; simp only [get] at *; split <;> omega

theorem length_merge (a b : Run) : (merge a b).length ≤ a.length + b.length := by
  fun_induction merge a b <;> simp only [List.length_cons, List.length_nil] at * <;> omega

theorem mem_merge (a b : Run) (lo : Nat) (ha : ∀ p ∈ a, lo < p.1) (hb : ∀ p ∈ b, lo < p.1) :
    ∀ p ∈ merge a b, lo < p.1 := by
  fun_induction merge a b <;> simp_all <;> assumption

theorem WF.merge {a b : Run} (ha : WF a) (hb : WF b) : WF (merge a b) := by
  fun_induction Lsm.merge a b with
  | case1 => exact hb
  | case2 => exact ha
  | case3 ka ca a kb cb b h ih =>
    cases ha with | cons h1 h2 h3 =>
    refine .cons h1 ?_ (ih h3 hb)
    apply mem_merge _ _ _ h2
    cases hb with | cons _ g2 _ =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h
    · have := g2 p hp; omega
  | case4 ka ca a kb cb b h h' ih =>
    cases hb with | cons h1 h2 h3 =>
    refine .cons h1 ?_ (ih ha h3)
    refine mem_merge _ _ _ ?_ h2
    cases ha with | cons _ g2 _ =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h'
    · have := g2 p hp; omega
  | case5 ka ca a kb cb b h h' h0 ih =>
    cases ha with | cons _ _ h3 =>
    cases hb with | cons _ _ g3 =>
    exact ih h3 g3
  | case6 ka ca a kb cb b h h' h0 ih =>
    have : ka = kb := by omega
    subst this
    cases ha with | cons _ h2 h3 =>
    cases hb with | cons _ g2 g3 =>
    exact .cons h0 (mem_merge _ _ _ h2 g2) (ih h3 g3)

theorem get_eq_zero {r : Run} {k : Nat} (h : ∀ p ∈ r, k < p.1) : get r k = 0 := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨k', c⟩ := p
    have h1 := h (k', c) (by simp)
    have h2 := ih (fun p hp => h p (by simp [hp]))
    simp only [get]
    simp only at h1
    rw [if_neg (by omega), h2]; rfl

theorem get_head {k c r} (h : WF ((k, c) :: r)) : get ((k, c) :: r) k = c ∧ c ≠ 0 := by
  cases h with | cons h1 h2 h3 =>
  simp [get, get_eq_zero h2, h1]

/-- A run is determined by its counts. -/
theorem WF.ext {a b : Run} (ha : WF a) (hb : WF b) (h : ∀ k, get a k = get b k) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons p b =>
      have := get_head hb; have := h p.1
      simp only [get] at *; omega
  | cons p a ih =>
    obtain ⟨ka, ca⟩ := p
    have ga := get_head ha
    cases b with
    | nil => have := h ka; rw [ga.1] at this; simp [get] at this; exact absurd this ga.2
    | cons q b =>
      obtain ⟨kb, cb⟩ := q
      have gb := get_head hb
      cases ha with | cons a1 a2 a3 =>
      cases hb with | cons b1 b2 b3 =>
      have hk : ka = kb := by
        rcases Nat.lt_trichotomy ka kb with hlt | heq | hlt
        · have : get ((kb, cb) :: b) ka = 0 := get_eq_zero (by
            intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · exact hlt
            · have := b2 p hp; omega)
          have := h ka; omega
        · exact heq
        · have : get ((ka, ca) :: a) kb = 0 := get_eq_zero (by
            intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · exact hlt
            · have := a2 p hp; omega)
          have := h kb; omega
      subst hk
      have hc : ca = cb := by have := h ka; omega
      subst hc
      have : a = b := ih a3 b3 (fun k => by have := h k; simp only [get] at this; omega)
      rw [this]

/-! ### Slices without mvcc -/

theorem wf_op (op : Op) : WF op.run := by
  refine .cons ?_ (by simp) .nil
  unfold Op.count; split <;> decide

theorem wf_raw (w : Ops) (a l : Nat) : WF (raw w a l) := by
  induction l with
  | zero => exact .nil
  | succ l ih => exact ih.merge (wf_op _)

theorem get_raw_add (w : Ops) (a l m k : Nat) :
    get (raw w a (l + m)) k = get (raw w a l) k + get (raw w (a + l) m) k := by
  induction m with
  | zero => simp [raw, get]
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [raw, get_merge, ih, Nat.add_assoc]
    omega

theorem merge_raw (w : Ops) (a l m : Nat) :
    merge (raw w a l) (raw w (a + l) m) = raw w a (l + m) :=
  ((wf_raw ..).merge (wf_raw ..)).ext (wf_raw ..)
    (fun k => by rw [get_merge, get_raw_add])

theorem length_raw (w : Ops) (a l : Nat) : (raw w a l).length ≤ l := by
  induction l with
  | zero => simp [raw]
  | succ l ih =>
    have := length_merge (raw w a l) (w (a + l)).run
    simp only [Op.run, List.length_cons, List.length_nil] at this
    simp only [raw, Op.run]; omega

def neg (r : Run) : Run := r.map fun p => (p.1, -p.2)

theorem get_neg (r : Run) (k : Nat) : get (neg r) k = - get r k := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    simp only [neg, List.map_cons, get] at *
    rw [ih]; split <;> omega

theorem wf_neg {r : Run} (h : WF r) : WF (neg r) := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 _ ih =>
    refine .cons (by omega) ?_ ih
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact h2 q hq

/-- A slice only contains differences between the collection before and after. -/
theorem length_raw_live (w : Ops) (a l : Nat) :
    (raw w a l).length ≤ (raw w 0 a).length + (raw w 0 (a + l)).length := by
  have : raw w a l = merge (neg (raw w 0 a)) (raw w 0 (a + l)) := by
    apply (wf_raw ..).ext ((wf_neg (wf_raw ..)).merge (wf_raw ..))
    intro k
    have := get_raw_add w 0 a l k
    rw [Nat.zero_add] at this
    rw [get_merge, get_neg]; omega
  rw [this]
  have := length_merge (neg (raw w 0 a)) (raw w 0 (a + l))
  simpa [neg] using this

theorem merge_raw_gap (w : Ops) (a l g m : Nat) (h : raw w (a + l) g = []) :
    merge (raw w a l) (raw w (a + l + g) m) = raw w a (l + g + m) :=
  ((wf_raw ..).merge (wf_raw ..)).ext (wf_raw ..) (fun k => by
    rw [get_merge, get_raw_add, get_raw_add, h]; simp [get, Nat.add_assoc])

/-! ### Workloads -/

structure Workload where
  /-- The result of merging operations `a, a+1, .., a+l-1`. -/
  run : Nat → Nat → Run
  /-- `merge e r c` is the result of merging an older run `r` with a newer run `c` at time `e`. -/
  merge : Nat → Run → Run → Run
  length_run : ∀ a l, (run a l).length ≤ l
  length_one : ∀ a, (run a 1).length = 1
  /-- A run only contains differences between the collection before and after. -/
  length_run_live : ∀ a l, (run a l).length ≤ (run 0 a).length + (run 0 (a + l)).length
  length_merge : ∀ e r c, (merge e r c).length ≤ r.length + c.length
  /-- Merging two runs is the same as merging all their operations. If there is a gap between them
  where all the operations cancelled out, that doesn't matter. -/
  merge_gap : ∀ a l g m, run (a + l) g = [] →
    merge (a + l + g + m) (run a l) (run (a + l + g) m) = run a (l + g + m)

/-- A workload without mvcc. -/
def plain (w : Ops) : Workload where
  run := raw w
  merge _ := merge
  length_run := length_raw w
  length_one a := by simp [raw, nil_merge, Op.run]
  length_run_live := length_raw_live w
  length_merge _ := length_merge
  merge_gap := merge_raw_gap w

instance : Coe Ops Workload := ⟨plain⟩

/-- The result of merging operations `a, a+1, .., a+l-1`. -/
def slice (w : Workload) (a l : Nat) : Run := w.run a l

/-- `n`: the number of rows needed to represent the collection after `t` operations. -/
def live (w : Workload) (t : Nat) : Nat := (slice w 0 t).length

theorem length_slice (w : Workload) (a l : Nat) : (slice w a l).length ≤ l := w.length_run a l

theorem length_slice_one (w : Workload) (a : Nat) : (slice w a 1).length = 1 := w.length_one a

theorem length_slice_live (w : Workload) (a l : Nat) :
    (slice w a l).length ≤ live w a + live w (a + l) := w.length_run_live a l

theorem slice_zero (w : Workload) (a : Nat) : slice w a 0 = [] :=
  List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (length_slice w a 0))

theorem live_zero (w : Workload) : live w 0 = 0 := by simp [live, slice_zero]

theorem merge_slice_gap (w : Workload) (a l g m : Nat) (h : slice w (a + l) g = []) :
    w.merge (a + l + g + m) (slice w a l) (slice w (a + l + g) m) = slice w a (l + g + m) :=
  w.merge_gap a l g m h

theorem merge_slice (w : Workload) (a l m : Nat) :
    w.merge (a + l + m) (slice w a l) (slice w (a + l) m) = slice w a (l + m) :=
  w.merge_gap a l 0 m (slice_zero w _)

theorem merge_slice_to (w : Workload) {a e N : Nat} (h1 : a ≤ e) (h2 : e ≤ N) :
    w.merge N (slice w a (e - a)) (slice w e (N - e)) = slice w a (N - a) := by
  have := merge_slice w a (e - a) (N - e)
  rwa [show a + (e - a) = e by omega, show e + (N - e) = N by omega,
    show e - a + (N - e) = N - a by omega] at this

theorem length_slice_add (w : Workload) (a l m : Nat) :
    (slice w a (l + m)).length ≤ (slice w a l).length + (slice w (a + l) m).length := by
  rw [← merge_slice]; exact w.length_merge ..

/-- Two gaps make a bigger gap. -/
theorem slice_gap_add (w : Workload) (a g h : Nat) (h1 : slice w a g = [])
    (h2 : slice w (a + g) h = []) : slice w a (g + h) = [] := by
  have := length_slice_add w a g h
  rw [h1, h2] at this
  exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 this)

/-! ### Slices of workloads without mvcc -/

theorem slice_succ (w : Ops) (a l : Nat) : slice w a (l + 1) = merge (slice w a l) (w (a + l)).run :=
  rfl

theorem merge_plain (w : Ops) (e : Nat) : (plain w).merge e = merge := rfl

theorem slice_one (w : Ops) (a : Nat) : slice w a 1 = (w a).run := by
  rw [slice_succ, slice_zero, nil_merge]; rfl

theorem wf_slice (w : Ops) (a l : Nat) : WF (slice w a l) := wf_raw w a l

theorem get_slice_add (w : Ops) (a l m k : Nat) :
    get (slice w a (l + m)) k = get (slice w a l) k + get (slice w (a + l) m) k :=
  get_raw_add w a l m k

/-- If a key isn't touched then it isn't in the slice. -/
theorem get_slice_untouched (w : Ops) (a l k : Nat)
    (h : ∀ s, a ≤ s → s < a + l → (w s).key ≠ k) : get (slice w a l) k = 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have h1 := ih (fun s h1 h2 => h s h1 (by omega))
    have h2 := h (a + l) (by omega) (by omega)
    simp [slice_succ, slice_zero, get_merge, h1, Op.run, get, h2]

/-- A slice depends only on the operations in it. -/
theorem slice_congr {w w' : Ops} {a l : Nat}
    (h : ∀ s, a ≤ s → s < a + l → w s = w' s) : slice w a l = slice w' a l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [slice_succ, slice_zero]
    rw [ih (fun s h1 h2 => h s h1 (by omega)), h (a + l) (by omega) (by omega)]

/-! ### Counting keys in a run -/

theorem length_ge {r : Run} (hr : WF r) (a m : Nat)
    (h : ∀ k, a ≤ k → k < a + m → get r k ≠ 0) : m ≤ r.length := by
  induction r generalizing a m with
  | nil =>
    cases m with
    | zero => simp
    | succ m => exact absurd rfl (h a (by omega) (by omega))
  | cons p r ih =>
    obtain ⟨k0, c⟩ := p
    cases hr with | cons h1 h2 h3 =>
    cases m with
    | zero => simp
    | succ m =>
      have hk : k0 ≤ a := by
        apply Nat.le_of_not_lt
        intro hlt
        refine h a (by omega) (by omega) (get_eq_zero ?_)
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hlt
        · have := h2 p hp; omega
      have := ih h3 (a + 1) m (fun k hk1 hk2 => by
        have := h k (by omega) (by omega)
        simp only [get] at this
        rw [if_neg (by omega)] at this
        omega)
      simp only [List.length_cons]; omega

theorem length_le {r : Run} (hr : WF r) (a m : Nat)
    (h : ∀ k, get r k ≠ 0 → a ≤ k ∧ k < a + m) : r.length ≤ m := by
  induction r generalizing a m with
  | nil => simp
  | cons p r ih =>
    obtain ⟨k0, c⟩ := p
    have g := get_head hr
    have hk := h k0 (by omega)
    cases hr with | cons h1 h2 h3 =>
    have := ih h3 (k0 + 1) (a + m - (k0 + 1)) (fun k hk => by
      have hlt : k0 < k := by
        apply Nat.lt_of_not_le
        intro hle
        exact hk (get_eq_zero fun p hp => by have := h2 p hp; omega)
      have := h k (by simp only [get]; rw [if_neg (by omega)]; omega)
      omega)
    simp only [List.length_cons]; omega

theorem get_raw_untouched (w : Ops) (a l k : Nat)
    (h : ∀ s, a ≤ s → s < a + l → (w s).key ≠ k) : get (raw w a l) k = 0 :=
  get_slice_untouched w a l k h

/-- Operations on consecutive keys never cancel, whether or not they are inserts or deletes. -/
theorem length_consecutive (w : Ops) (a l k0 : Nat) (h : ∀ i, i < l → (w (a + i)).key = k0 + i) :
    (raw w a l).length = l := by
  apply Nat.le_antisymm (length_raw ..)
  apply length_ge (wf_raw ..) k0
  induction l with
  | zero => intros; omega
  | succ l ih =>
    intro k h1 h2
    simp only [raw, get_merge, Op.run, get, h l (by omega)]
    by_cases hk : k = k0 + l
    · have : get (raw w a l) k = 0 := get_raw_untouched w a l k (by
        intro s s1 s2
        have := h (s - a) (by omega)
        rw [show a + (s - a) = s by omega] at this
        omega)
      rw [this, if_pos hk.symm]
      unfold Op.count; split <;> decide
    · rw [if_neg (by omega)]
      have := ih (fun i hi => h i (by omega)) k h1 (by omega)
      omega

/-- Any interval pair of keys gives a lower bound on the size of a run. -/
theorem length_ge_two {r : Run} (hr : WF r) (x p y q : Nat) (hxy : x + p ≤ y)
    (h1 : ∀ k, x ≤ k → k < x + p → get r k ≠ 0) (h2 : ∀ k, y ≤ k → k < y + q → get r k ≠ 0) :
    p + q ≤ r.length := by
  induction r generalizing x p with
  | nil =>
    cases p with
    | zero => have := length_ge hr y q h2; omega
    | succ p => exact absurd rfl (h1 x (by omega) (by omega))
  | cons e r ih =>
    obtain ⟨k0, c⟩ := e
    cases p with
    | zero => have := length_ge hr y q h2; omega
    | succ p =>
      cases hr with | cons g1 g2 g3 =>
      have hk : k0 ≤ x := by
        apply Nat.le_of_not_lt
        intro hlt
        refine h1 x (by omega) (by omega) (get_eq_zero ?_)
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hlt
        · have := g2 p hp; omega
      have tail : ∀ k, k0 < k → get ((k0, c) :: r) k ≠ 0 → get r k ≠ 0 := by
        intro k hk h
        simp only [get] at h
        rw [if_neg (by omega)] at h
        omega
      have := ih g3 (x + 1) p (by omega)
        (fun k hk1 hk2 => tail k (by omega) (h1 k (by omega) (by omega)))
        (fun k hk1 hk2 => tail k (by omega) (h2 k hk1 hk2))
      simp only [List.length_cons]; omega

/-- Any interval pair of keys gives an upper bound on the size of a run. -/
theorem length_le_two_intervals {r : Run} (hr : WF r) (x p y q : Nat) (hxy : x + p ≤ y)
    (h : ∀ k, get r k ≠ 0 → (x ≤ k ∧ k < x + p) ∨ (y ≤ k ∧ k < y + q)) : r.length ≤ p + q := by
  induction r generalizing x p with
  | nil => simp
  | cons e r ih =>
    obtain ⟨k0, c⟩ := e
    have g := get_head hr
    have hr' := hr
    cases hr with | cons g1 g2 g3 =>
    have tail : ∀ k, get r k ≠ 0 → k0 < k ∧ get ((k0, c) :: r) k ≠ 0 := by
      intro k hk
      have hlt : k0 < k := by
        apply Nat.lt_of_not_le
        intro hle
        exact hk (get_eq_zero fun p hp => by have := g2 p hp; omega)
      refine ⟨hlt, ?_⟩
      simp only [get]; rw [if_neg (by omega)]; omega
    rcases h k0 (by omega) with hk | hk
    · have := ih g3 (k0 + 1) (x + p - (k0 + 1)) (by omega) (fun k hk' => by
        have ⟨t1, t2⟩ := tail k hk'
        have := h k t2
        omega)
      simp only [List.length_cons]; omega
    · have := length_le hr' y q (fun k hk' => by
        have hle : k0 ≤ k := by
          apply Nat.le_of_not_lt
          intro hlt
          refine hk' (get_eq_zero ?_)
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hlt
          · have := g2 p hp; omega
        have := h k hk'
        omega)
      omega

/-- Operations on consecutive keys never cancel. -/
theorem get_slice_consecutive (w : Ops) (a l k0 : Nat) (b : Bool)
    (h : ∀ i, i < l → w (a + i) = ⟨k0 + i, b⟩) (k : Nat) :
    get (slice w a l) k = if k0 ≤ k ∧ k < k0 + l then (Op.count ⟨0, b⟩) else 0 := by
  induction l with
  | zero => simp only [slice_succ, slice_zero, get]; rw [if_neg (by omega)]
  | succ l ih =>
    simp only [slice_succ, slice_zero, get_merge, ih (fun i hi => h i (by omega)), h l (by omega), Op.run, get,
      Op.count]
    cases b <;> grind

theorem length_slice_consecutive (w : Ops) (a l k0 : Nat) (b : Bool)
    (h : ∀ i, i < l → w (a + i) = ⟨k0 + i, b⟩) : (slice w a l).length = l := by
  apply Nat.le_antisymm (length_slice ..)
  apply length_ge (wf_slice ..) k0
  intro k h1 h2
  rw [get_slice_consecutive w a l k0 b h, if_pos ⟨h1, h2⟩]
  unfold Op.count; split <;> decide

/-! ### Workloads -/

/-- Insert a new key every time. -/
def insertOnly : Ops := fun t => ⟨t, true⟩

theorem length_insertOnly (a l : Nat) : (slice insertOnly a l).length = l :=
  length_slice_consecutive _ _ _ a true (fun _ _ => rfl)

theorem live_insertOnly (t : Nat) : live insertOnly t = t := length_insertOnly 0 t

/-- Insert a new key every time, except that at time `d` we delete key `0`. -/
def insertThenDelete (d : Nat) : Ops := fun t => if t = d then ⟨0, false⟩ else ⟨t, true⟩

theorem insertThenDelete_prefix (d a l : Nat) (h : a + l ≤ d) :
    slice (insertThenDelete d) a l = slice insertOnly a l :=
  slice_congr fun s _ _ => by unfold insertThenDelete insertOnly; rw [if_neg (by omega)]

theorem get_insertThenDelete_before (d l : Nat) (h0 : 0 < l) (h : l ≤ d) :
    get (slice (insertThenDelete d) 0 l) 0 = 1 := by
  rw [insertThenDelete_prefix d 0 l (by omega),
    get_slice_consecutive insertOnly 0 l 0 true (by simp [insertOnly]), if_pos (by omega)]
  rfl

theorem get_insertThenDelete_after (d t : Nat) (h0 : 0 < d) (h : d < t) :
    get (slice (insertThenDelete d) 0 t) 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = (d + 1) + m := ⟨t - (d + 1), by omega⟩
  rw [get_slice_add, get_slice_untouched _ _ m 0 (by
    intro s h1 h2; simp only [insertThenDelete]; rw [if_neg (by omega)]; simp only; omega)]
  simp only [slice_succ, slice_zero, get_merge, get_insertThenDelete_before d d h0 (Nat.le_refl _)]
  simp [insertThenDelete, Op.run, get, Op.count]

theorem live_insertThenDelete (d t : Nat) : live (insertThenDelete d) t ≤ t := length_slice ..

/-- Aligned slices before time `T` don't contain any cancellations. -/
def Full (w : Workload) (T : Nat) : Prop :=
  ∀ i b, 2 ^ i ∣ b → b + 2 ^ i ≤ T → (slice w b (2 ^ i)).length = 2 ^ i

theorem full_insertOnly (T : Nat) : Full insertOnly T := fun _ _ _ _ => length_insertOnly ..

/-! ### Arithmetic -/

theorem two_pow_succ (i : Nat) : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega

theorem log2_le {n j : Nat} (h : n ≤ 2 ^ j) : n.log2 ≤ j := by
  by_cases hn : n = 0
  · subst hn; simp
  · have := (Nat.log2_lt (k := j + 1) hn).2 (by rw [two_pow_succ]; have := Nat.two_pow_pos j; omega)
    omega

theorem lookupCost_le {rs : List Run} {j : Nat} (h : ∀ r ∈ rs, r.length ≤ 2 ^ j) :
    lookupCost rs ≤ rs.length * (j + 1) := by
  induction rs with
  | nil => simp [lookupCost]
  | cons r rs ih =>
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := log2_le (h r List.mem_cons_self)
    simp only [lookupCost, List.length_cons, Nat.add_mul]; omega

theorem space_append (a b : List Run) : space (a ++ b) = space a + space b := by
  induction a with
  | nil => simp [space]
  | cons r a ih => simp only [List.cons_append, space, ih]; omega

/-! ### Sums of powers of two -/

/-- The sum of all `2^i` that divide `N`, for `i <= L`. -/
def charge : Nat → Nat → Nat
  | 0, _ => 1
  | L + 1, N => charge L N + if 2 ^ (L + 1) ∣ N then 2 ^ (L + 1) else 0

theorem le_charge {L e N : Nat} (he : e ≤ L) (hd : 2 ^ e ∣ N) : 2 ^ e ≤ charge L N := by
  induction L with
  | zero => have : e = 0 := by omega
            subst this; simp [charge]
  | succ L ih =>
    simp only [charge]
    by_cases h : e = L + 1
    · subst h; rw [if_pos hd]; omega
    · have := ih (by omega); omega

theorem charge_le {L N P : Nat} (h : ∀ i, i ≤ L → 2 ^ i ∣ N → 2 ^ i ≤ P) :
    charge L N + 1 ≤ 2 * P := by
  induction L generalizing P with
  | zero => have := h 0 (by omega) (by simp); simp [charge] at *; omega
  | succ L ih =>
    simp only [charge]
    split
    · rename_i hd
      have h1 := h (L + 1) (by omega) hd
      have h2 := ih (P := 2 ^ L) (fun i hi _ => Nat.pow_le_pow_right (by omega) hi)
      rw [two_pow_succ] at *; omega
    · have := ih (P := P) (fun i hi hd => h i (by omega) hd); omega

/-- The sum of `charge` over `1..T`. -/
def charges (L : Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => charges L T + charge L (T + 1)

theorem charges_zero (T : Nat) : charges 0 T = T := by
  induction T with
  | zero => rfl
  | succ T ih => simp [charges, charge, ih]

theorem charges_succ (L T : Nat) :
    charges (L + 1) T = charges L T + 2 ^ (L + 1) * (T / 2 ^ (L + 1)) := by
  induction T with
  | zero => simp [charges]
  | succ T ih =>
    simp only [charges, charge, ih, Nat.succ_div]
    split
    · rw [Nat.mul_add]; omega
    · simp only [Nat.add_zero]; omega

theorem charges_le (L T : Nat) : charges L T ≤ T * (L + 1) := by
  induction L with
  | zero => simp [charges_zero]
  | succ L ih =>
    have := Nat.mul_div_le T (2 ^ (L + 1))
    rw [charges_succ, Nat.mul_add T (L + 1) 1]; omega

theorem charges_eq (j L : Nat) (h : L ≤ j) : charges L (2 ^ j) = 2 ^ j * (L + 1) := by
  induction L with
  | zero => simp [charges_zero]
  | succ L ih =>
    rw [charges_succ, ih (by omega), Nat.mul_div_cancel' (Nat.pow_dvd_pow 2 h),
      Nat.mul_add _ (L + 1) 1]
    omega

theorem charges_ge (L T : Nat) : T * (L + 1) ≤ charges L T + 2 ^ (L + 1) := by
  induction L with
  | zero => simp [charges_zero]
  | succ L ih =>
    have e := Nat.div_add_mod T (2 ^ (L + 1))
    have m := Nat.mod_lt T (Nat.two_pow_pos (L + 1))
    have p := two_pow_succ (L + 1)
    rw [charges_succ, Nat.mul_add T (L + 1) 1]; omega

theorem charges_mul (j L q : Nat) (h : L ≤ j) : charges L (2 ^ j * q) = 2 ^ j * q * (L + 1) := by
  induction L with
  | zero => simp [charges_zero]
  | succ L ih =>
    rw [charges_succ, ih (by omega),
      Nat.mul_div_cancel' (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) ⟨q, rfl⟩), Nat.mul_add _ (L + 1) 1]
    omega

/-- If no larger power of two divides `N` then `charge` stops growing. -/
theorem charge_stop {i j N : Nat} (h : ¬ 2 ^ (i + 1) ∣ N) : charge j N ≤ charge i N := by
  induction j with
  | zero =>
    have := le_charge (L := i) (e := 0) (N := N) (by omega) (by simp)
    simpa [charge] using this
  | succ j ih =>
    by_cases hj : j + 1 ≤ i
    · clear ih
      obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i - (j + 1), by omega⟩
      clear h hj
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih => rw [← Nat.add_assoc]; simp only [charge] at *; omega
    · have : ¬ 2 ^ (j + 1) ∣ N := fun hd => h (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd)
      simp only [charge, if_neg this]; omega

/-! ### A workload where the collection shrinks -/

/-- Insert `2^j` keys, delete all but two of them, and then insert and delete the same key
forever. -/
def stuck (j : Nat) : Ops := fun t =>
  if t < 2 ^ j then ⟨t, true⟩
  else if t < 2 ^ (j + 1) - 2 then ⟨t - 2 ^ j, false⟩
  else ⟨2 ^ j, t % 2 = 0⟩

theorem full_stuck (j : Nat) : Full (stuck j) (2 ^ (j + 1) - 2) := by
  intro i b hd hb
  have hi := Nat.two_pow_pos i
  have hj := two_pow_succ j
  have hij : i ≤ j := by
    apply Nat.le_of_not_lt
    intro hlt
    have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hlt
    omega
  by_cases hlt : b < 2 ^ j
  · have : b + 2 ^ i ≤ 2 ^ j := by
      obtain ⟨q, rfl⟩ := hd
      obtain ⟨p, hp⟩ := Nat.pow_dvd_pow 2 hij
      rw [hp] at hlt ⊢
      have := Nat.mul_le_mul_left (2 ^ i) (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hlt))
      rwa [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
    apply length_slice_consecutive _ _ _ b true
    intro k hk
    simp only [stuck]; rw [if_pos (by omega)]
  · apply length_slice_consecutive _ _ _ (b - 2 ^ j) false
    intro k hk
    simp only [stuck]; rw [if_neg (by omega), if_pos (by omega)]
    congr 1; omega

/-- What `stuck` has done after the setup. -/
theorem get_stuck_setup (j k : Nat) (hj : 2 ≤ j) :
    get (slice (stuck j) 0 (2 ^ (j + 1) - 2)) k =
      if 2 ^ j - 2 ≤ k ∧ k < 2 ^ j then 1 else 0 := by
  have hp := two_pow_succ j
  have h4 : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  have e : 2 ^ (j + 1) - 2 = 2 ^ j + (2 ^ j - 2) := by omega
  rw [e, get_slice_add, Nat.zero_add,
    get_slice_consecutive _ 0 _ 0 true (by intro i hi; simp only [stuck]; rw [if_pos (by omega)]),
    get_slice_consecutive _ (2 ^ j) _ 0 false (by
      intro i hi
      simp only [stuck]; rw [if_neg (by omega), if_pos (by omega)]
      congr 1; omega)]
  simp only [Op.count]
  generalize 2 ^ j = B at *
  grind

theorem stuck_loop (j : Nat) (hj : 2 ≤ j) (m : Nat) (b : Bool) :
    stuck j (2 ^ (j + 1) - 2 + 2 * m + b.toNat) = ⟨2 ^ j, !b⟩ := by
  have hp := two_pow_succ j
  have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  simp only [stuck]
  rw [if_neg (by omega), if_neg (by omega)]
  cases b
  · simp; omega
  · simp; omega

theorem get_stuck (j m k : Nat) (hj : 2 ≤ j) :
    get (slice (stuck j) 0 (2 ^ (j + 1) - 2 + 2 * m)) k =
      if 2 ^ j - 2 ≤ k ∧ k < 2 ^ j then 1 else 0 := by
  induction m with
  | zero => exact get_stuck_setup j k hj
  | succ m ih =>
    have e : 2 ^ (j + 1) - 2 + 2 * (m + 1) = 2 ^ (j + 1) - 2 + 2 * m + 1 + 1 := by omega
    have h1 := stuck_loop j hj m false
    have h2 := stuck_loop j hj m true
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at h1 h2
    rw [e]
    simp only [slice_succ, slice_zero, get_merge, ih, Nat.zero_add, h1, h2, Op.run, get, Op.count]
    simp
    grind

/-- The collection peaks at `2^j` keys and is then reduced to at most 3. Key `0` is deleted. -/
theorem live_stuck (j t : Nat) (hj : 2 ≤ j) (ht : 2 ^ (j + 1) - 2 ≤ t) :
    live (stuck j) (2 ^ j) = 2 ^ j ∧
    (∀ s, live (stuck j) s ≤ 2 ^ j) ∧
    live (stuck j) t ≤ 3 ∧
    get (slice (stuck j) 0 t) 0 = 0 := by
  have hp := two_pow_succ j
  have h4 : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  have hget : ∀ t k, 2 ^ (j + 1) - 2 ≤ t → get (slice (stuck j) 0 t) k ≠ 0 →
      2 ^ j - 2 ≤ k ∧ k < 2 ^ j - 2 + 3 := by
    intro t k ht hk
    obtain ⟨m, hm | hm⟩ : ∃ m, t = 2 ^ (j + 1) - 2 + 2 * m ∨ t = 2 ^ (j + 1) - 2 + 2 * m + 1 :=
      ⟨(t - (2 ^ (j + 1) - 2)) / 2, by omega⟩
    · rw [hm, get_stuck j m k hj] at hk
      apply Decidable.byContradiction
      intro hc; exact hk (if_neg (by omega))
    · have h1 := stuck_loop j hj m false
      simp only [Bool.toNat_false, Nat.add_zero] at h1
      apply Decidable.byContradiction
      intro hc
      apply hk
      rw [hm]
      simp only [slice_succ, slice_zero, get_merge, get_stuck j m k hj, Nat.zero_add, h1, Op.run, get]
      rw [if_neg (by omega), if_neg (by omega)]
      rfl
  have hlive : ∀ t, 2 ^ (j + 1) - 2 ≤ t → live (stuck j) t ≤ 3 := fun t ht =>
    length_le (wf_slice ..) (2 ^ j - 2) 3 (fun k hk => hget t k ht hk)
  refine ⟨?_, ?_, hlive t ht, ?_⟩
  · exact length_slice_consecutive _ 0 _ 0 true
      (by intro i hi; simp only [stuck]; rw [if_pos (by omega)])
  · intro s
    by_cases hs : 2 ^ (j + 1) - 2 ≤ s
    · have := hlive s hs; omega
    · apply length_le (wf_slice ..) 0 (2 ^ j)
      intro k hk
      refine ⟨by omega, ?_⟩
      apply Nat.lt_of_not_le
      intro hle
      apply hk
      apply get_slice_untouched
      intro x h1 h2
      simp only [stuck]
      split
      · simp only; omega
      · rw [if_pos (by omega)]; simp only; omega
  · apply Decidable.byContradiction
    intro hc
    have := hget t 0 ht hc
    omega

/-! ### A workload where the collection stays small forever -/

/-- Forever: insert `2^j` new keys, and then delete them all. -/
def pulse (j : Nat) : Ops := fun t =>
  let q := t / (2 * 2 ^ j)
  let o := t % (2 * 2 ^ j)
  if o < 2 ^ j then ⟨q * 2 ^ j + o, true⟩ else ⟨q * 2 ^ j + (o - 2 ^ j), false⟩

theorem pulse_insert (j q o : Nat) (h : o < 2 ^ j) :
    pulse j (2 * 2 ^ j * q + o) = ⟨q * 2 ^ j + o, true⟩ := by
  have h1 : (2 * 2 ^ j * q + o) / (2 * 2 ^ j) = q := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h2 : (2 * 2 ^ j * q + o) % (2 * 2 ^ j) = o := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [pulse, h1, h2, if_pos h]

theorem pulse_delete (j q o : Nat) (h : o < 2 ^ j) :
    pulse j (2 * 2 ^ j * q + 2 ^ j + o) = ⟨q * 2 ^ j + o, false⟩ := by
  have h1 : (2 * 2 ^ j * q + (2 ^ j + o)) / (2 * 2 ^ j) = q := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h2 : (2 * 2 ^ j * q + (2 ^ j + o)) % (2 * 2 ^ j) = 2 ^ j + o := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.add_assoc]
  simp only [pulse, h1, h2]
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- Every time is either in the insert half or the delete half of some pulse. -/
theorem pulse_cases (j t : Nat) :
    ∃ q o, o < 2 ^ j ∧ (t = 2 * 2 ^ j * q + o ∨ t = 2 * 2 ^ j * q + 2 ^ j + o) := by
  have hp := Nat.two_pow_pos j
  have e := Nat.div_add_mod t (2 * 2 ^ j)
  have m := Nat.mod_lt t (show 2 * 2 ^ j > 0 by omega)
  by_cases h : t % (2 * 2 ^ j) < 2 ^ j
  · exact ⟨t / (2 * 2 ^ j), t % (2 * 2 ^ j), h, .inl e.symm⟩
  · exact ⟨t / (2 * 2 ^ j), t % (2 * 2 ^ j) - 2 ^ j, by omega, .inr (by omega)⟩

theorem get_pulses (j q k : Nat) : get (slice (pulse j) 0 (2 * 2 ^ j * q)) k = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have e : 2 * 2 ^ j * (q + 1) = 2 * 2 ^ j * q + (2 ^ j + 2 ^ j) := by rw [Nat.mul_add]; omega
    rw [e, get_slice_add, ih, get_slice_add, Nat.zero_add,
      get_slice_consecutive _ _ _ (q * 2 ^ j) true (fun i hi => pulse_insert j q i hi),
      get_slice_consecutive _ _ _ (q * 2 ^ j) false (fun i hi => pulse_delete j q i hi)]
    split <;> simp [Op.count]

/-- The collection never has more than `2^j` keys. -/
theorem live_pulse (j t : Nat) : live (pulse j) t ≤ 2 ^ j := by
  obtain ⟨q, o, ho, ht⟩ := pulse_cases j t
  apply length_le (wf_slice ..) (q * 2 ^ j)
  intro k hk
  obtain ⟨d, hd, rfl⟩ : ∃ d, d ≤ 2 * 2 ^ j ∧ t = 2 * 2 ^ j * q + d := by
    rcases ht with h | h
    · exact ⟨o, by omega, h⟩
    · exact ⟨2 ^ j + o, by omega, by omega⟩
  rw [get_slice_add, get_pulses, Nat.zero_add] at hk
  apply Decidable.byContradiction
  intro hc
  apply hk
  rw [get_slice_untouched]
  · rfl
  · intro s h1 h2
    by_cases hs : s < 2 * 2 ^ j * q + 2 ^ j
    · have := pulse_insert j q (s - 2 * 2 ^ j * q) (by omega)
      rw [show 2 * 2 ^ j * q + (s - 2 * 2 ^ j * q) = s by omega] at this
      rw [this]; simp only; omega
    · have := pulse_delete j q (s - (2 * 2 ^ j * q + 2 ^ j)) (by omega)
      rw [show 2 * 2 ^ j * q + 2 ^ j + (s - (2 * 2 ^ j * q + 2 ^ j)) = s by omega] at this
      rw [this]; simp only; omega

/-- Aligned slices of up to `2^j` operations don't contain any cancellations. -/
theorem length_pulse (j i b : Nat) (hi : i ≤ j) (hd : 2 ^ i ∣ b) :
    (slice (pulse j) b (2 ^ i)).length = 2 ^ i := by
  obtain ⟨q, o, ho, hb⟩ := pulse_cases j b
  obtain ⟨p, hp⟩ := Nat.pow_dvd_pow 2 hi
  have hpos := Nat.two_pow_pos i
  have hdj : 2 ^ i ∣ 2 ^ j := ⟨p, hp⟩
  have hdq : 2 ^ i ∣ 2 * 2 ^ j * q := Nat.dvd_trans hdj ⟨2 * q, by
    rw [Nat.mul_comm 2, Nat.mul_assoc]⟩
  have hdo : 2 ^ i ∣ o := by
    rcases hb with rfl | rfl
    · exact (Nat.dvd_add_right hdq).1 hd
    · exact (Nat.dvd_add_right (Nat.dvd_add hdq hdj)).1 hd
  have hfit : o + 2 ^ i ≤ 2 ^ j := by
    obtain ⟨x, rfl⟩ := hdo
    rw [hp] at ho ⊢
    have := Nat.mul_le_mul_left (2 ^ i) (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left ho))
    rwa [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
  rcases hb with rfl | rfl
  · apply length_slice_consecutive _ _ _ (q * 2 ^ j + o) true
    intro x hx
    rw [Nat.add_assoc, pulse_insert j q (o + x) (by omega), Nat.add_assoc]
  · apply length_slice_consecutive _ _ _ (q * 2 ^ j + o) false
    intro x hx
    rw [Nat.add_assoc _ o x, pulse_delete j q (o + x) (by omega), Nat.add_assoc]

end Lsm

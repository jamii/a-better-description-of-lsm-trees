import Lsm.Mvcc

/-!
A generalization of algorithm 3 (`Clock`), with parameters:

* `F` - the fanout.
* `R` - the number of runs per level. `R = 1` is levelling, `R = F` is tiering.
* `K` - the size of level 0.

We have a list of runs. For each `i` such that `F^i > K`, every `R * F^(i-1)` operations we take the
oldest run with at most `F^i` keys and merge it with all newer runs.
-/

namespace Lsm.General

structure Params where
  F : Nat
  R : Nat
  K : Nat
  hF : 2 ≤ F
  hR : 1 ≤ R
  hRF : R ≤ F
  hK : 1 ≤ K

/-- A run with `s` keys is allowed to be merged every `R * F^e` operations. -/
def Allowed (p : Params) (s e : Nat) : Prop := s ≤ p.F ^ (e + 1) ∧ p.K < p.F ^ (e + 1)

instance (p s e) : Decidable (Allowed p s e) := by unfold Allowed; infer_instance

/-- Find the first `e` which is allowed. -/
def search (p : Params) (s : Nat) : Nat → Nat → Nat
  | 0, e => e
  | fuel + 1, e => if Allowed p s e then e else search p s fuel (e + 1)

/-- The smallest `e` which is allowed. -/
def expo (p : Params) (s : Nat) : Nat := search p s (s + p.K) 0

/-- How often a run with `s` keys is merged. -/
def period (p : Params) (s : Nat) : Nat := p.R * p.F ^ expo p s

/-- Merge the oldest run that is due at time `N`, if any, with all newer runs, including the new run
`c`. Runs are ordered from oldest to newest. Returns the new runs and the number of entries
written by merges. -/
def collapse (p : Params) (mg : Run → Run → Run) (N : Nat) : List Run → Run → List Run × Nat
  | [], c => ([c], 0)
  | r :: rs, c =>
    if period p r.length ∣ N then
      let m := (r :: rs).foldr mg c
      ([m], m.length)
    else
      let (rs', cost) := collapse p mg N rs c
      (r :: rs', cost)

structure State where
  /-- Oldest run first. -/
  runs : List Run := []
  /-- Total entries written by merges. -/
  merged : Nat := 0

/-- The state after `t` operations. -/
def state (p : Params) (w : Workload) : Nat → State
  | 0 => {}
  | t + 1 =>
    let s := state p w t
    let (runs, cost) := collapse p (w.merge (t + 1)) (t + 1) s.runs (slice w t 1)
    { runs, merged := s.merged + cost }

def reads (s : State) : Nat := s.runs.length

/-! ### When to merge -/

theorem F_pow_pos (p : Params) (e : Nat) : 0 < p.F ^ e :=
  Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) p.hF)

theorem F_pow_mono (p : Params) {d e : Nat} (h : d ≤ e) : p.F ^ d ≤ p.F ^ e :=
  Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) p.hF) h

theorem allowed_mono {p s d e} (h : d ≤ e) (ha : Allowed p s d) : Allowed p s e :=
  ⟨Nat.le_trans ha.1 (F_pow_mono p (by omega)),
    Nat.lt_of_lt_of_le ha.2 (F_pow_mono p (by omega))⟩

theorem lt_F_pow (p : Params) (e : Nat) : e < p.F ^ e :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left p.hF e)

theorem allowed_big (p : Params) (s : Nat) : Allowed p s (s + p.K) := by
  have h1 := lt_F_pow p (s + p.K)
  have h2 := F_pow_mono p (show s + p.K ≤ s + p.K + 1 by omega)
  exact ⟨by omega, by omega⟩

theorem search_spec {p s} (fuel e : Nat) (h : Allowed p s (e + fuel)) :
    Allowed p s (search p s fuel e) ∧ ∀ x, e ≤ x → Allowed p s x → search p s fuel e ≤ x := by
  induction fuel generalizing e with
  | zero => exact ⟨h, fun x hx _ => hx⟩
  | succ fuel ih =>
    simp only [search]
    split
    · rename_i ha; exact ⟨ha, fun x hx _ => hx⟩
    · rename_i ha
      obtain ⟨h1, h2⟩ := ih (e + 1) (by rwa [show e + 1 + fuel = e + (fuel + 1) by omega])
      refine ⟨h1, fun x hx hax => h2 x ?_ hax⟩
      by_cases hxe : x = e
      · subst hxe; exact absurd hax ha
      · omega

theorem expo_allowed (p : Params) (s : Nat) : Allowed p s (expo p s) :=
  (search_spec _ 0 (by rw [Nat.zero_add]; exact allowed_big p s)).1

theorem expo_le {p s x} (h : Allowed p s x) : expo p s ≤ x :=
  (search_spec _ 0 (by rw [Nat.zero_add]; exact allowed_big p s)).2 x (Nat.zero_le _) h

/-- This is the same as the description above. -/
theorem period_dvd (p : Params) (s N : Nat) :
    period p s ∣ N ↔ ∃ i, p.K < p.F ^ i ∧ p.R * p.F ^ (i - 1) ∣ N ∧ s ≤ p.F ^ i := by
  constructor
  · intro h
    exact ⟨expo p s + 1, (expo_allowed p s).2, h, (expo_allowed p s).1⟩
  · rintro ⟨i, h1, h2, h3⟩
    cases i with
    | zero => have := p.hK; simp at h1; omega
    | succ i =>
      exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (expo_le ⟨h3, h1⟩))) h2

/-- The smallest period: how many operations we buffer before merging. -/
def buffer (p : Params) : Nat := period p 0

theorem expo_zero_le (p : Params) (s : Nat) : expo p 0 ≤ expo p s :=
  expo_le ⟨by simp, (expo_allowed p s).2⟩

theorem period_pos (p : Params) (s : Nat) : 0 < period p s := Nat.mul_pos p.hR (F_pow_pos p _)

/-- If a run had fewer keys, or level 0 was smaller, then it would be merged more often. -/
theorem F_pow_expo (p : Params) (s : Nat) : p.F ^ expo p s ≤ max p.K s := by
  have hK := p.hK
  generalize he : expo p s = e
  cases e with
  | zero => simp; omega
  | succ e =>
    apply Nat.le_of_not_lt
    intro hlt
    have := expo_le (p := p) (s := s) (x := e) ⟨by omega, by omega⟩
    omega

/-- A run with `s` keys is merged at least every `R * max(K, s)` operations. -/
theorem period_le (p : Params) (s : Nat) : period p s ≤ p.R * max p.K s :=
  Nat.mul_le_mul_left _ (F_pow_expo p s)

/-- We buffer between `R*K/F` and `R*K` operations. -/
theorem buffer_bounds (p : Params) : p.R * p.K < p.F * buffer p ∧ buffer p ≤ p.R * p.K := by
  constructor
  · have h := Nat.mul_lt_mul_of_pos_left (expo_allowed p 0).2 (show 0 < p.R from p.hR)
    unfold buffer period
    rwa [Nat.pow_succ, Nat.mul_comm _ p.F, Nat.mul_left_comm] at h
  · have := period_le p 0
    rwa [show max p.K 0 = p.K by omega] at this

/-- A run with at most `K * F^j` keys is at most `j` levels above the buffer. -/
theorem expo_le_add {p : Params} {s j : Nat} (h : s ≤ p.K * p.F ^ j) : expo p s ≤ expo p 0 + j := by
  have h0 := (expo_allowed p 0).2
  have h1 := Nat.mul_le_mul_right (p.F ^ j) (Nat.le_of_lt h0)
  rw [← Nat.pow_add, show expo p 0 + 1 + j = expo p 0 + j + 1 by omega] at h1
  exact expo_le ⟨by omega, Nat.lt_of_lt_of_le h0 (F_pow_mono p (by omega))⟩

/-! ### Every run is a slice, and is merged on schedule -/

/-- `rs` cover the operations `[a, t)`. -/
def Inv (p : Params) (w : Workload) (t : Nat) : Nat → List Run → Prop
  | a, [] => a = t
  | a, r :: rs => ∃ l, 1 ≤ l ∧ r = slice w a l ∧
      (∀ s, a + l < s → s ≤ t → ¬ period p r.length ∣ s) ∧ Inv p w t (a + l) rs

theorem inv_le {p w t a rs} (h : Inv p w t a rs) : a ≤ t := by
  induction rs generalizing a with
  | nil => exact Nat.le_of_eq h
  | cons r rs ih => obtain ⟨l, -, -, -, h⟩ := h; have := ih h; omega

theorem foldr_merge {p w t a rs} (h : Inv p w t a rs) :
    rs.foldr (w.merge (t + 1)) (slice w t 1) = slice w a (t + 1 - a) := by
  induction rs generalizing a with
  | nil =>
    have h : a = t := h
    subst h
    rw [show a + 1 - a = 1 by omega]; rfl
  | cons r rs ih =>
    obtain ⟨l, -, rfl, -, h⟩ := h
    have hle := inv_le h
    rw [List.foldr_cons, ih h]
    have := merge_slice_to w (show a ≤ a + l by omega) (show a + l ≤ t + 1 by omega)
    rwa [show a + l - a = l by omega] at this

theorem inv_collapse {p w t a rs} (h : Inv p w t a rs) :
    Inv p w (t + 1) a (collapse p (w.merge (t + 1)) (t + 1) rs (slice w t 1)).1 := by
  induction rs generalizing a with
  | nil =>
    have h : a = t := h
    subst h
    exact ⟨1, by omega, rfl, by intro s h1 h2; omega, rfl⟩
  | cons r rs ih =>
    have hfold := foldr_merge h
    have hle := inv_le h
    obtain ⟨l, hl, hr, hg, h⟩ := h
    have hle' := inv_le h
    simp only [collapse]
    split
    · rw [hfold]
      exact ⟨t + 1 - a, by omega, rfl, by intro s h1 h2; omega, by simp only [Inv]; omega⟩
    · rename_i hnd
      refine ⟨l, hl, hr, ?_, ih h⟩
      intro s h1 h2
      by_cases hs : s = t + 1
      · subst hs; exact hnd
      · exact hg s h1 (by omega)

theorem inv_state (p : Params) (w : Workload) (t : Nat) : Inv p w t 0 (state p w t).runs := by
  induction t with
  | zero => rfl
  | succ t ih => exact inv_collapse ih

/-- Reads return the right answer. -/
theorem correct (p : Params) (w : Ops) (t k : Nat) :
    lookup (state p w t).runs k = get (slice w 0 t) k := by
  suffices ∀ rs a, Inv p w t a rs → get (slice w 0 a) k + lookup rs k = get (slice w 0 t) k by
    have := this _ _ (inv_state p w t)
    rw [slice_zero] at this
    simpa [get] using this
  intro rs
  induction rs with
  | nil => intro a h; have h : a = t := h; subst h; simp [lookup]
  | cons r rs ih =>
    intro a h
    obtain ⟨l, -, rfl, -, h⟩ := h
    have := ih _ h
    rw [get_slice_add, Nat.zero_add] at this
    simp only [lookup]; omega

/-! ### Read: O(R * (K + log_F(n/K))) runs -/

theorem length_le_ops {p w t a rs} (h : Inv p w t a rs) : rs.length ≤ t - a := by
  induction rs generalizing a with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨l, hl, -, -, h⟩ := h
    have := ih h
    have := inv_le h
    simp only [List.length_cons]; omega

/-- There are at most `R` runs for each power of `F`. -/
theorem length_aux {p w t} (d : Nat) {a : Nat} {rs : List Run} (h : Inv p w t a rs)
    (hg : t < a + p.R * p.F ^ (expo p 0 + d)) : rs.length + 1 ≤ buffer p + p.R * d := by
  induction d generalizing a rs with
  | zero =>
    have := length_le_ops h
    have hb : buffer p = p.R * p.F ^ (expo p 0 + 0) := rfl
    have := inv_le h
    simp only [Nat.mul_zero, Nat.add_zero] at *
    omega
  | succ d ih =>
    have hX := period_pos p 0
    have hX : 0 < buffer p := hX
    suffices ∀ (rs : List Run) (a q : Nat), Inv p w t a rs → t < a + q * p.F ^ (expo p 0 + d + 1) →
        rs.length + 1 ≤ q + (buffer p + p.R * d) by
      have := this rs a p.R h hg
      rw [Nat.mul_add, Nat.mul_one]; omega
    intro rs
    induction rs with
    | nil => intro a q _ _; simp only [List.length_nil]; omega
    | cons r rs ih2 =>
      intro a q h hq
      obtain ⟨l, hl, hr, hg, h⟩ := h
      have hle := inv_le h
      simp only [List.length_cons]
      by_cases hbig : p.F ^ (expo p 0 + d + 1) < r.length
      · -- a big run uses up lots of operations
        have hlen := length_slice w a l
        rw [← hr] at hlen
        cases q with
        | zero => omega
        | succ q =>
          rw [Nat.add_mul, Nat.one_mul] at hq
          have := ih2 (a + l) q h (by omega)
          omega
      · -- everything after a small run is recent
        have he : expo p r.length ≤ expo p 0 + d :=
          expo_le ⟨by omega, (allowed_mono (show expo p 0 ≤ expo p 0 + d by omega)
            (expo_allowed p 0)).2⟩
        have hgap := Clock.gap (period_pos p _) hg
        have hper : period p r.length ≤ p.R * p.F ^ (expo p 0 + d) :=
          Nat.mul_le_mul_left _ (F_pow_mono p he)
        have := ih h (by omega)
        have hqpos : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with hq0 | hq0
          · subst hq0; omega
          · exact hq0
        omega

/-! ### Everything depends only on the size at the last full merge -/

theorem space_aux {p w t a rs} (h : Inv p w t a rs) : space rs ≤ t - a := by
  induction rs generalizing a with
  | nil => simp [space]
  | cons r rs ih =>
    obtain ⟨l, -, rfl, -, h⟩ := h
    have := ih h
    have := inv_le h
    have := length_slice w a l
    simp only [space]; omega

/-- Every run is a slice. -/
theorem mem_aux {p w t a rs} (h : Inv p w t a rs) :
    ∀ r ∈ rs, ∃ b l, a ≤ b ∧ b + l ≤ t ∧ r = slice w b l := by
  induction rs generalizing a with
  | nil => simp
  | cons x rs ih =>
    obtain ⟨l, -, rfl, -, h⟩ := h
    have hle := inv_le h
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨a, l, Nat.le_refl _, hle, rfl⟩
    · obtain ⟨b, l', h1, h2, h3⟩ := ih h r hr
      exact ⟨b, l', by omega, h2, h3⟩

/-- The oldest run contains everything up to time `h`. -/
theorem oldest (p : Params) (w : Workload) (t : Nat) (ht : 0 < t) :
    ∃ h rs, h ≤ t ∧ (state p w t).runs = slice w 0 h :: rs ∧ Inv p w t h rs ∧
      t < h + period p (live w h) := by
  have hinv := inv_state p w t
  generalize (state p w t).runs = rs at *
  cases rs with
  | nil => have h : 0 = t := hinv; omega
  | cons r rs =>
    obtain ⟨l, hl, hr, hg, h⟩ := hinv
    rw [Nat.zero_add] at *
    refine ⟨l, rs, inv_le h, by rw [hr], h, ?_⟩
    have := Clock.gap (period_pos p _) hg
    rwa [hr] at this

/-- Let `h` be the time of the last full merge, and `n` be the size of the collection at that time.
* The last full merge was less than `R * max(K, n)` operations ago.
* We have at most `R * (K + log_F(n/K))` runs.
* We store at most `n + R * max(K, n)` entries. -/
theorem last_full_merge (p : Params) (w : Workload) (t : Nat) :
    ∃ h, h ≤ t ∧ t < h + p.R * max p.K (live w h) ∧
      (∀ j, live w h ≤ p.K * p.F ^ j → reads (state p w t) ≤ p.R * (p.K + j)) ∧
      space (state p w t).runs ≤ live w h + p.R * max p.K (live w h) := by
  by_cases ht : t = 0
  · subst ht
    have := Nat.mul_pos p.hR (show 0 < max p.K (live w 0) by have := p.hK; omega)
    exact ⟨0, by omega, by omega, by simp [reads, state], by simp [state, space]⟩
  · obtain ⟨h, rs, h1, h2, h3, h4⟩ := oldest p w t (by omega)
    have hper := period_le p (live w h)
    have hsp := space_aux h3
    refine ⟨h, h1, by omega, ?_, ?_⟩
    · intro j hj
      have hb := (buffer_bounds p).2
      have hle := Nat.mul_le_mul_left p.R (F_pow_mono p (expo_le_add hj))
      have hlen := length_aux j h3 (by unfold period at h4; omega)
      rw [reads, h2, List.length_cons, Nat.mul_add]; omega
    · rw [h2]
      simp only [space]
      have : (slice w 0 h).length = live w h := rfl
      omega

/-- If the collection never had more than `K * F^j` keys then we have at most `R * (K + j)` runs. -/
theorem reads_le (p : Params) (w : Workload) (t j : Nat)
    (hM : ∀ s, s ≤ t → live w s ≤ p.K * p.F ^ j) : reads (state p w t) ≤ p.R * (p.K + j) := by
  obtain ⟨h, h1, -, h3, -⟩ := last_full_merge p w t
  exact h3 j (hM h h1)

theorem lookupCost_le_ops {p w t a rs} (h : Inv p w t a rs) : lookupCost rs ≤ t - a := by
  induction rs generalizing a with
  | nil => simp [lookupCost]
  | cons r rs ih =>
    obtain ⟨l, hl, hr, -, h⟩ := h
    have := ih h
    have := inv_le h
    have hlen := length_slice w a l
    rw [← hr] at hlen
    have hlog : r.length.log2 + 1 ≤ l := by
      by_cases h0 : r.length = 0
      · rw [h0]; simpa using hl
      · have := (Nat.log2_lt h0).2 (Nat.lt_two_pow_self (n := r.length))
        omega
    simp only [lookupCost]; omega

/-- There are at most `R` runs for each power of `F`, and each of them costs at most `X`. -/
theorem lookupCost_aux {p w t X} (d : Nat) {a : Nat} {rs : List Run} (h : Inv p w t a rs)
    (hX : ∀ r ∈ rs, r.length.log2 + 1 ≤ X) (hg : t < a + p.R * p.F ^ (expo p 0 + d)) :
    lookupCost rs ≤ buffer p + p.R * d * X := by
  induction d generalizing a rs with
  | zero =>
    have := lookupCost_le_ops h
    have hb : buffer p = p.R * p.F ^ (expo p 0 + 0) := rfl
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at *
    omega
  | succ d ih =>
    suffices ∀ (rs : List Run) (a q : Nat), Inv p w t a rs → (∀ r ∈ rs, r.length.log2 + 1 ≤ X) →
        t < a + q * p.F ^ (expo p 0 + d + 1) → lookupCost rs ≤ q * X + (buffer p + p.R * d * X) by
      have := this rs a p.R h hX hg
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]; omega
    intro rs
    induction rs with
    | nil => intro a q _ _ _; simp [lookupCost]
    | cons r rs ih2 =>
      intro a q h hX hq
      obtain ⟨l, hl, hr, hg, h⟩ := h
      have hle := inv_le h
      have hr1 := hX r List.mem_cons_self
      have hX' : ∀ r ∈ rs, r.length.log2 + 1 ≤ X := fun x hx => hX x (List.mem_cons_of_mem _ hx)
      simp only [lookupCost]
      by_cases hbig : p.F ^ (expo p 0 + d + 1) < r.length
      · have hlen := length_slice w a l
        rw [← hr] at hlen
        cases q with
        | zero => omega
        | succ q =>
          rw [Nat.add_mul, Nat.one_mul] at hq
          have := ih2 (a + l) q h hX' (by omega)
          rw [Nat.add_mul q 1 X, Nat.one_mul]
          omega
      · have he : expo p r.length ≤ expo p 0 + d :=
          expo_le ⟨by omega, (allowed_mono (show expo p 0 ≤ expo p 0 + d by omega)
            (expo_allowed p 0)).2⟩
        have hgap := Clock.gap (period_pos p _) hg
        have hper : period p r.length ≤ p.R * p.F ^ (expo p 0 + d) :=
          Nat.mul_le_mul_left _ (F_pow_mono p he)
        have := ih h hX' (by omega)
        have hqpos : 1 * X ≤ q * X := by
          apply Nat.mul_le_mul_right
          rcases Nat.eq_zero_or_pos q with hq0 | hq0
          · subst hq0; omega
          · exact hq0
        omega

/-- Let `h` be the time of the last full merge, and `n` be the size of the collection at that time.
Binary searching every run touches at most `R*K + (1 + R * log_F(n/K)) * log2(R * max(K, n))` keys. -/
theorem lookupCost_last_full_merge (p : Params) (w : Workload) (t : Nat) :
    ∃ h, h ≤ t ∧ t < h + p.R * max p.K (live w h) ∧
      ∀ j X, live w h ≤ p.K * p.F ^ j → p.R * max p.K (live w h) < 2 ^ X →
        lookupCost (state p w t).runs ≤ p.R * p.K + (1 + p.R * j) * X := by
  by_cases ht : t = 0
  · subst ht
    have := Nat.mul_pos p.hR (show 0 < max p.K (live w 0) by have := p.hK; omega)
    exact ⟨0, by omega, by omega, by simp [lookupCost, state]⟩
  · obtain ⟨h, rs, h1, h2, h3, h4⟩ := oldest p w t (by omega)
    have hper := period_le p (live w h)
    refine ⟨h, h1, by omega, ?_⟩
    intro j X hj hX
    have hmax := Nat.mul_le_mul_right (max p.K (live w h)) p.hR
    have hXpos : 0 < X := by
      rcases Nat.eq_zero_or_pos X with h0 | h0
      · have := p.hK; subst h0; simp at hX; omega
      · exact h0
    have hlog : ∀ s, s < 2 ^ X → s.log2 + 1 ≤ X := by
      intro s hs
      by_cases h0 : s = 0
      · subst h0; simpa using hXpos
      · have := (Nat.log2_lt h0).2 hs; omega
    have hb := (buffer_bounds p).2
    have hle := Nat.mul_le_mul_left p.R (F_pow_mono p (expo_le_add hj))
    have hcost := lookupCost_aux (X := X) j h3 (by
      intro r hr
      obtain ⟨b, l, k1, k2, rfl⟩ := mem_aux h3 r hr
      have := length_slice w b l
      exact hlog _ (by omega)) (by unfold period at h4; omega)
    have hold := hlog (live w h) (by omega)
    have hlive : (slice w 0 h).length = live w h := rfl
    rw [h2]
    simp only [lookupCost, hlive]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- If the collection used to have at most `M` keys, but since time `t0` has had at most `n`, then
after another `R * max(K, M)` operations the bounds depend only on `n`. -/
theorem recovers (p : Params) (w : Workload) (t0 t M n j : Nat) (hM : ∀ s, s ≤ t → live w s ≤ M)
    (hn : ∀ s, t0 ≤ s → s ≤ t → live w s ≤ n) (ht : t0 + p.R * max p.K M ≤ t)
    (hj : n ≤ p.K * p.F ^ j) :
    reads (state p w t) ≤ p.R * (p.K + j) ∧
    space (state p w t).runs ≤ n + p.R * max p.K n := by
  obtain ⟨h, h1, h2, h3, h4⟩ := last_full_merge p w t
  have hMh := hM h h1
  have hR := Nat.mul_le_mul_left p.R (show max p.K (live w h) ≤ max p.K M by omega)
  have hh := hn h (by omega) h1
  have hR' := Nat.mul_le_mul_left p.R (show max p.K (live w h) ≤ max p.K n by omega)
  exact ⟨h3 j (by omega), by omega⟩

/-! ### Lag: O(R * max(K, n)) -/

/-- If key `k` was deleted before time `d` and not touched since, then it can only still be in
storage if the last full merge was before time `d`, in which case it was less than
`R * max(K, n)` operations ago, where `n` is the size of the collection at that time. -/
theorem lag_last_full_merge (p : Params) (w : Ops) (d t k : Nat) (hdel : get (slice w 0 d) k = 0)
    (hunt : ∀ s, d ≤ s → s < t → (w s).key ≠ k) (hp : Present (state p w t).runs k) :
    ∃ h, h < d ∧ t < h + p.R * max p.K (live w h) := by
  obtain ⟨r, hr, hne⟩ := hp
  by_cases ht : t = 0
  · subst ht; simp [state] at hr
  · obtain ⟨h, rs, h1, h2, h3, h4⟩ := oldest p w t (by omega)
    have hper := period_le p (live w h)
    refine ⟨h, ?_, by omega⟩
    apply Nat.lt_of_not_le
    intro hle
    apply hne
    rw [h2] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · obtain ⟨m, rfl⟩ : ∃ m, h = d + m := ⟨h - d, by omega⟩
      rw [get_slice_add, hdel, get_slice_untouched]
      · rfl
      · intro s a b; exact hunt s (by omega) (by omega)
    · obtain ⟨b, l, k1, k2, rfl⟩ := mem_aux h3 r hr
      apply get_slice_untouched
      intro s a b; exact hunt s (by omega) (by omega)

/-- The same, but with mvcc. (Compare `Mvcc.clock_lag`.) -/
theorem mvcc_lag (p : Params) (m : Mvcc) (d t k : Nat)
    (hold : ∀ s, s < t → m.phi t (m.ops s).key = k → s < d ∧ m.phi d (m.ops s).key = k)
    (hdel : get (slice m.workload 0 d) k = 0)
    (hp : m.PresentAt t (state p m.workload t).runs k) :
    ∃ h, h < d ∧ t < h + p.R * max p.K (live m.workload h) := by
  obtain ⟨r, hr, q, hq, hk⟩ := hp
  by_cases ht : t = 0
  · subst ht; simp [state] at hr
  · obtain ⟨h, rs, h1, h2, h3, h4⟩ := oldest p m.workload t (by omega)
    have hper := period_le p (live m.workload h)
    refine ⟨h, ?_, by omega⟩
    apply Nat.lt_of_not_le
    intro hle
    rw [h2] at hr
    refine Mvcc.gone m hle h1 hold hdel ?_ hq hk
    rcases List.mem_cons.1 hr with rfl | hr
    · exact .inl rfl
    · exact .inr (mem_aux h3 r hr)

/-! ### Write: O((1 + F/R) * (1 + log_F(n/K))) entries per operation -/

/-- The sum of all `F^e` where `R*F^e` divides `N`, for the first `d` allowed values of `e`. -/
def charge (p : Params) (N : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => charge p N d + if p.R * p.F ^ (expo p 0 + d) ∣ N then p.F ^ (expo p 0 + d) else 0

theorem le_charge {p : Params} {N d x : Nat} (hx : x < d) (hd : p.R * p.F ^ (expo p 0 + x) ∣ N) :
    p.F ^ (expo p 0 + x) ≤ charge p N d := by
  induction d with
  | zero => omega
  | succ d ih =>
    simp only [charge]
    by_cases h : x = d
    · subst h; rw [if_pos hd]; omega
    · have := ih (by omega); omega

/-- The sum of `charge` over `1..T`. -/
def charges (p : Params) (d : Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => charges p d T + charge p (T + 1) d

theorem charges_zero (p : Params) (T : Nat) : charges p 0 T = 0 := by
  induction T with
  | zero => rfl
  | succ T ih => simp [charges, charge, ih]

theorem charges_succ (p : Params) (d T : Nat) : charges p (d + 1) T =
    charges p d T + p.F ^ (expo p 0 + d) * (T / (p.R * p.F ^ (expo p 0 + d))) := by
  induction T with
  | zero => simp [charges]
  | succ T ih =>
    simp only [charges, charge, ih, Nat.succ_div]
    split
    · rw [Nat.mul_add]; omega
    · simp only [Nat.add_zero]; omega

theorem charges_le (p : Params) (d T : Nat) : p.R * charges p d T ≤ d * T := by
  induction d with
  | zero => simp [charges_zero]
  | succ d ih =>
    have := Nat.mul_div_le T (p.R * p.F ^ (expo p 0 + d))
    rw [charges_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.add_mul]
    omega

/-- If we merge, then we start either from the beginning of the first run or after the end of it, and
the size of the merge is bounded by how often we do it. -/
theorem collapse_cost {p w t a rs} (h : Inv p w t a rs) :
    let cost := (collapse p (w.merge (t + 1)) (t + 1) rs (slice w t 1)).2
    cost = 0 ∨ ∃ b e, a ≤ b ∧ b ≤ t ∧
      (b = a ∨ ∃ l, a + l ≤ b ∧ t < a + l + period p (slice w a l).length) ∧
      expo p 0 ≤ e ∧ p.R * p.F ^ e ∣ t + 1 ∧ cost ≤ (p.F + p.R) * p.F ^ e ∧
      cost = (slice w b (t + 1 - b)).length := by
  induction rs generalizing a with
  | nil => left; rfl
  | cons r rs ih =>
    have hfold := foldr_merge h
    have hle := inv_le h
    obtain ⟨l, hl, hr, hg, h⟩ := h
    have hle' := inv_le h
    simp only [collapse]
    split
    · rename_i hd
      right
      refine ⟨a, expo p r.length, Nat.le_refl _, hle, .inl rfl, expo_zero_le _ _, hd, ?_, by rw [hfold]⟩
      rw [hfold]
      have hgap := Clock.gap (period_pos p _) hg
      have h1 := (expo_allowed p r.length).1
      have h2 := length_slice_add w a l (t + 1 - (a + l))
      have h3 := length_slice w (a + l) (t + 1 - (a + l))
      rw [show l + (t + 1 - (a + l)) = t + 1 - a by omega, ← hr] at h2
      unfold period at hgap
      rw [Nat.pow_succ, Nat.mul_comm] at h1
      rw [Nat.add_mul]
      simp only
      omega
    · rcases ih h with h0 | ⟨b, e, h1, h2, -, h4, h5, h6, h7⟩
      · left; exact h0
      · right
        exact ⟨b, e, by omega, h2, .inr ⟨l, h1, by rw [← hr]; exact Clock.gap (period_pos p _) hg⟩, h4, h5, h6, h7⟩

theorem merged_mono (p : Params) (w : Workload) (t d : Nat) :
    (state p w t).merged ≤ (state p w (t + d)).merged := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => rw [← Nat.add_assoc]; simp only [state]; omega

/-- Once enough time has passed, the last full merge was after `t0`. -/
theorem recent {p : Params} {w : Workload} {t0 t l : Nat} (ht : (p.R + 1) * (t0 + p.K) ≤ t)
    (hg : t < l + period p (live w l)) : t0 ≤ l := by
  apply Nat.le_of_not_lt
  intro hlt
  have hlen : live w l ≤ l := length_slice ..
  have hper := period_le p (live w l)
  have hR := Nat.mul_le_mul_left p.R (show max p.K (live w l) ≤ t0 + p.K by omega)
  rw [Nat.add_mul, Nat.one_mul] at ht
  omega

/-- Over a window of `W` operations starting at time `t0`, during which the collection never has
more than `n` keys, merges write at most `(1 + F/R) * (1 + log_F(2n/K))` entries per operation, plus a
constant that doesn't depend on `W`. -/
theorem write_amp_le (p : Params) (w : Workload) (t0 n j : Nat) (hj : 2 * n ≤ p.K * p.F ^ j) :
    ∃ C, ∀ W, (∀ s, t0 ≤ s → s ≤ t0 + W → live w s ≤ n) →
      p.R * (state p w (t0 + W)).merged ≤
        p.R * (state p w t0).merged + W * ((p.F + p.R) * (1 + j)) + C := by
  have hL : 2 * n ≤ p.F ^ (expo p 0 + (1 + j)) := by
    have h1 := Nat.mul_le_mul_right (p.F ^ j) (Nat.le_of_lt (expo_allowed p 0).2)
    rw [← Nat.pow_add, Nat.add_assoc] at h1
    omega
  have hd : 1 ≤ 1 + j := by omega
  generalize 1 + j = d at hL hd ⊢
  generalize hT : (p.R + 1) * (t0 + p.K) = T
  have hT0 : t0 ≤ T := by
    rw [← hT, Nat.add_mul, Nat.one_mul]; omega
  refine ⟨p.R * (state p w T).merged + T * ((p.F + p.R) * d), ?_⟩
  intro W hn
  by_cases hW : t0 + W ≤ T
  · have := merged_mono p w (t0 + W) (T - (t0 + W))
    rw [show t0 + W + (T - (t0 + W)) = T by omega] at this
    have := Nat.mul_le_mul_left p.R this
    omega
  · obtain ⟨x, hx⟩ : ∃ x, t0 + W = T + x := ⟨t0 + W - T, by omega⟩
    rw [hx] at hn ⊢
    suffices (state p w (T + x)).merged ≤ (state p w T).merged + (p.F + p.R) * charges p d (T + x) by
      have h1 := Nat.mul_le_mul_left p.R this
      have h2 := Nat.mul_le_mul_left (p.F + p.R) (charges_le p d (T + x))
      have h3 := Nat.mul_le_mul_right ((p.F + p.R) * d) (show x ≤ W by omega)
      rw [Nat.mul_add, Nat.mul_left_comm] at h1
      have h4 : (p.F + p.R) * (d * (T + x)) = T * ((p.F + p.R) * d) + x * ((p.F + p.R) * d) := by
        rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_comm _ T, Nat.mul_comm _ x]
      omega
    clear hx hW
    induction x with
    | zero => simp only [Nat.add_zero]; omega
    | succ x ih =>
      have ih := ih (fun s h1 h2 => hn s h1 (by omega))
      rw [← Nat.add_assoc] at hn ⊢
      generalize ht : T + x = t at *
      have hcost : (collapse p (w.merge (t + 1)) (t + 1) (state p w t).runs (slice w t 1)).2 ≤
          (p.F + p.R) * charge p (t + 1) d := by
        rcases collapse_cost (inv_state p w t) with h0 | ⟨b, e, h1, h2, h3, h4, h5, h6, h7⟩
        · rw [h0]; exact Nat.zero_le _
        · have hb : live w b ≤ n := by
            rcases h3 with rfl | ⟨l, g1, g2⟩
            · simp [live_zero]
            · rw [Nat.zero_add] at g1 g2
              have := recent (t0 := t0) (by omega) g2
              exact hn b (by omega) (by omega)
          have hN := hn (t + 1) (by omega) (by omega)
          have hlen := length_slice_live w b (t + 1 - b)
          rw [show b + (t + 1 - b) = t + 1 by omega, ← h7] at hlen
          obtain ⟨y, rfl⟩ : ∃ y, e = expo p 0 + y := ⟨e - expo p 0, by omega⟩
          by_cases hy : y < d
          · exact Nat.le_trans h6 (Nat.mul_le_mul_left _ (le_charge hy h5))
          · have hdvd : p.R * p.F ^ (expo p 0 + (d - 1)) ∣ t + 1 :=
              Nat.dvd_trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by omega))) h5
            have hc := le_charge (d := d) (by omega) hdvd
            have hpow : p.F ^ (expo p 0 + d) = p.F * p.F ^ (expo p 0 + (d - 1)) := by
              rw [show expo p 0 + d = expo p 0 + (d - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
            have hm1 := Nat.mul_le_mul_left p.F hc
            have hm2 : p.F * charge p (t + 1) d ≤ (p.F + p.R) * charge p (t + 1) d :=
              Nat.mul_le_mul_right _ (by omega)
            omega
      simp only [state, charges, Nat.mul_add]
      omega

end Lsm.General

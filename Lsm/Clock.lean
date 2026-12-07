import Lsm.RunCount

/-!
Algorithm 3: after the `N`th operation, for the largest `i` such that `2^i` divides `N`, merge levels
`0` through `i`. Put the result on the lowest level `j` such that it has at most `2^j` keys.
-/

namespace Lsm.Clock

/-- Each level has zero or more runs. (We'll prove that it's actually zero or one.) -/
abbrev Levels := List (List Run)

/-- The lowest `j` such that `s <= 2^j`. -/
def level (s : Nat) : Nat := if s ≤ 1 then 0 else (s - 1).log2 + 1

/-- Remove all the runs from each level `i` where `2^i` divides `N`, and merge them with `c`.
The first level in the list is level `i`. Returns the merged run and the remaining levels. -/
def drain (mg : Run → Run → Run) (N : Nat) : Nat → Levels → Run → Run × Levels
  | _, [], c => (c, [])
  | i, l :: ls, c =>
    if 2 ^ i ∣ N then
      let (m, ls') := drain mg N (i + 1) ls (mergeAll mg l c)
      (m, [] :: ls')
    else (c, l :: ls)

/-- Add a run to level `j`. -/
def addAt : Nat → Run → Levels → Levels
  | 0, m, [] => [[m]]
  | 0, m, l :: ls => (m :: l) :: ls
  | j + 1, m, [] => [] :: addAt j m []
  | j + 1, m, l :: ls => l :: addAt j m ls

structure State where
  /-- Level 0 first. -/
  levels : Levels := []
  /-- Number of operations so far. -/
  time : Nat := 0
  /-- Total entries written so far. -/
  written : Nat := 0

def step (mg : Run → Run → Run) (s : State) (c : Run) : State :=
  let time := s.time + 1
  let (m, levels) := drain mg time 0 s.levels c
  { levels := addAt (level m.length) m levels, time, written := s.written + 1 + m.length }

/-- The state after `t` operations. -/
def state (w : Workload) : Nat → State
  | 0 => {}
  | t + 1 => step (w.merge (t + 1)) (state w t) (slice w t 1)

def runs (s : State) : List Run := s.levels.flatten

def reads (s : State) : Nat := (runs s).length

theorem time_state (w : Workload) (t : Nat) : (state w t).time = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [state, step, ih]

/-! ### Levels -/

theorem level_le {s j : Nat} : level s ≤ j ↔ s ≤ 2 ^ j := by
  have := Nat.two_pow_pos j
  unfold level
  split
  · omega
  · have := Nat.log2_lt (n := s - 1) (k := j) (by omega)
    omega

theorem le_level (s : Nat) : s ≤ 2 ^ level s := level_le.1 (Nat.le_refl _)

theorem level_bound (s : Nat) : 2 ^ level s ≤ 2 * s + 1 := by
  unfold level; split
  · simp
  · have : 2 ^ (s - 1).log2 ≤ s - 1 := Nat.log2_self_le (by omega)
    rw [two_pow_succ]; omega

theorem level_two_pow (e : Nat) : level (2 ^ e) = e := by
  apply Nat.le_antisymm (level_le.2 (Nat.le_refl _))
  exact (Nat.pow_le_pow_iff_right (a := 2) (by decide)).1 (le_level (2 ^ e))

/-! ### Every run is a slice, and is merged as soon as the clock allows -/

/-- `ls` are the levels from `i` onwards. They cover the operations `[0, e)`, older operations are
on higher levels, the run on level `k` was created at a multiple of `2^(k-1)`, and hasn't missed a
multiple of `2^k`. -/
def Inv (w : Workload) (t : Nat) : Nat → Nat → Levels → Prop
  | _, e, [] => e = 0
  | i, e, [] :: ls => Inv w t (i + 1) e ls
  | i, e, [r] :: ls => ∃ a l, 1 ≤ l ∧ a + l = e ∧ r = slice w a l ∧ level r.length = i ∧
      (∀ p, i = p + 1 → 2 ^ p ∣ e) ∧ (∀ s, e < s → s ≤ t → ¬ 2 ^ i ∣ s) ∧ Inv w t (i + 1) a ls
  | _, _, (_ :: _ :: _) :: _ => False

/-- No run is due to be merged at time `N`. -/
def Quiet (N : Nat) : Nat → Levels → Prop
  | _, [] => True
  | i, l :: ls => (l = [] ∨ ¬ 2 ^ i ∣ N) ∧ Quiet N (i + 1) ls

/-- Every run is on a higher level than `m` will be. -/
def Above (m : Run) : Nat → Levels → Prop
  | _, [] => True
  | i, l :: ls => (l = [] ∨ level m.length < i) ∧ Above m (i + 1) ls

theorem quiet_of_not_dvd {N i} (ls : Levels) (h : ¬ 2 ^ i ∣ N) : Quiet N i ls := by
  induction ls generalizing i with
  | nil => trivial
  | cons l ls ih =>
    exact ⟨.inr h, ih fun hd => h (Nat.dvd_trans ⟨2, Nat.pow_succ ..⟩ hd)⟩

theorem above_of_lt {m i} (ls : Levels) (h : level m.length < i) : Above m i ls := by
  induction ls generalizing i with
  | nil => trivial
  | cons l ls ih => exact ⟨.inr h, ih (by omega)⟩

theorem inv_tick {w t i e ls} (h : Inv w t i e ls) (hq : Quiet (t + 1) i ls) :
    Inv w (t + 1) i e ls := by
  induction ls generalizing i e with
  | nil => exact h
  | cons l ls ih =>
    match l, h with
    | [], h => exact ih (i := i + 1) h hq.2
    | [r], ⟨a, l, h1, h2, h3, h4, hp, h5, h6⟩ =>
      refine ⟨a, l, h1, h2, h3, h4, hp, ?_, ih h6 hq.2⟩
      intro s s1 s2
      by_cases hs : s = t + 1
      · subst hs
        rcases hq.1 with hq | hq
        · simp at hq
        · exact hq
      · exact h5 s s1 (by omega)

/-- If level `p+1` isn't due to be merged but level `p` is,
then at most `2^p` operations have happened since level `p+1` was created. -/
theorem stop_gap {p e t : Nat} (h1 : 2 ^ p ∣ t + 1) (h2 : ¬ 2 ^ (p + 1) ∣ t + 1)
    (hg : ∀ s, e < s → s ≤ t → ¬ 2 ^ (p + 1) ∣ s) : t + 1 ≤ e + 2 ^ p := by
  obtain ⟨q, hq⟩ := h1
  have hp := Nat.two_pow_pos p
  have hodd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · exfalso
      apply h2
      exact ⟨q / 2, by rw [hq, Nat.pow_succ, Nat.mul_assoc]; congr 1; omega⟩
    · exact h
  have heq : 2 ^ (p + 1) * (q / 2) + 2 ^ p = t + 1 := by
    rw [hq, Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add_one]; congr 1; omega
  apply Nat.le_of_not_lt
  intro hlt
  refine hg (2 ^ (p + 1) * (q / 2)) ?_ ?_ ⟨_, rfl⟩ <;> omega

theorem inv_drain {w t i e ls c} (h : Inv w t i e ls) (he : e ≤ t)
    (hc : c = slice w e (t + 1 - e)) (hlen : c.length ≤ 2 ^ i)
    (hi : ∀ p, i = p + 1 → 2 ^ p ∣ t + 1) :
    ∃ a, a ≤ e ∧ (drain (w.merge (t + 1)) (t + 1) i ls c).1 = slice w a (t + 1 - a) ∧
      Inv w t i a (drain (w.merge (t + 1)) (t + 1) i ls c).2 ∧
      Quiet (t + 1) i (drain (w.merge (t + 1)) (t + 1) i ls c).2 ∧
      Above (drain (w.merge (t + 1)) (t + 1) i ls c).1 i (drain (w.merge (t + 1)) (t + 1) i ls c).2 ∧
      ∃ p, 2 ^ p ∣ t + 1 ∧ (drain (w.merge (t + 1)) (t + 1) i ls c).1.length ≤ 2 * 2 ^ p := by
  have hsize : ∃ p, 2 ^ p ∣ t + 1 ∧ c.length ≤ 2 * 2 ^ p := by
    cases i with
    | zero => exact ⟨0, by simp, by simp at *; omega⟩
    | succ p => exact ⟨p, hi p rfl, by rwa [two_pow_succ] at hlen⟩
  induction ls generalizing i e c with
  | nil => exact ⟨e, Nat.le_refl _, hc, h, trivial, trivial, hsize⟩
  | cons l ls ih =>
    by_cases hd : 2 ^ i ∣ t + 1
    · have hp := two_pow_succ i
      simp only [drain, if_pos hd]
      match l, h with
      | [], h =>
        have h : Inv w t (i + 1) e ls := h
        obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := ih (i := i + 1) (c := c) h he hc (by omega)
          (by intro p hp; have : i = p := by omega
              subst this; exact hd) hsize
        exact ⟨a, h1, h2, h3, ⟨.inl rfl, h4⟩, ⟨.inl rfl, h5⟩, h6⟩
      | [r], ⟨a, l, g1, g2, g3, g4, _, g5, g6⟩ =>
        have hr : r.length ≤ 2 ^ i := level_le.1 (by omega)
        have hm : w.merge (t + 1) r c = slice w a (t + 1 - a) := by
          subst g2
          have := merge_slice w a l (t + 1 - (a + l))
          rw [show a + l + (t + 1 - (a + l)) = t + 1 by omega,
            show l + (t + 1 - (a + l)) = t + 1 - a by omega] at this
          rw [hc, g3, this]
        have hml := w.length_merge (t + 1) r c
        obtain ⟨a', h1, h2, h3, h4, h5, h6⟩ := ih (i := i + 1) (c := w.merge (t + 1) r c) g6 (by omega) hm
          (by omega)
          (by intro p hp; have : i = p := by omega
              subst this; exact hd) ⟨i, hd, by omega⟩
        exact ⟨a', by omega, h2, h3, ⟨.inl rfl, h4⟩, ⟨.inl rfl, h5⟩, h6⟩
    · simp only [drain, if_neg hd]
      refine ⟨e, Nat.le_refl _, hc, h, quiet_of_not_dvd _ hd, ⟨?_, ?_⟩, hsize⟩
      · match l, h with
        | [], _ => exact .inl rfl
        | [r], ⟨a, l, g1, g2, g3, g4, _, g5, g6⟩ =>
          right
          cases i with
          | zero => simp at hd
          | succ p =>
            have := stop_gap (hi p rfl) hd g5
            have hcl := length_slice w e (t + 1 - e)
            rw [← hc] at hcl
            have := level_le.2 (show c.length ≤ 2 ^ p by omega)
            omega
      · apply above_of_lt
        have := level_le.2 hlen
        omega

theorem inv_addAt {w t i a ls m} (j : Nat) (h : Inv w t i a ls) (ha : a < t)
    (hm : m = slice w a (t - a)) (hj : level m.length = i + j) (hab : Above m i ls)
    (hp : ∀ p, level m.length = p + 1 → 2 ^ p ∣ t) :
    Inv w t i t (addAt j m ls) := by
  induction ls generalizing i j with
  | nil =>
    induction j generalizing i with
    | zero => exact ⟨a, t - a, by omega, by omega, hm, hj, fun p h => hp p (by omega), by intro s h1 h2; omega, h⟩
    | succ j ih => exact ih (i := i + 1) h (by omega) trivial
  | cons l ls ih =>
    have hl : l = [] := by
      rcases hab.1 with h | h
      · exact h
      · omega
    subst hl
    cases j with
    | zero => exact ⟨a, t - a, by omega, by omega, hm, hj, fun p h => hp p (by omega), by intro s h1 h2; omega, h⟩
    | succ j => exact ih (i := i + 1) j h (by omega) hab.2

theorem drain_state (w : Workload) (t : Nat) (h : Inv w t 0 t (state w t).levels) :
    let d := drain (w.merge (t + 1)) (t + 1) 0 (state w t).levels (slice w t 1)
    ∃ a, a ≤ t ∧ d.1 = slice w a (t + 1 - a) ∧ Inv w t 0 a d.2 ∧ Quiet (t + 1) 0 d.2 ∧
      Above d.1 0 d.2 ∧ ∃ p, 2 ^ p ∣ t + 1 ∧ d.1.length ≤ 2 * 2 ^ p :=
  inv_drain h (Nat.le_refl _) (c := slice w t 1)
    (by rw [show t + 1 - t = 1 by omega]) (by simp [length_slice_one]) (by intro p hp; omega)

theorem inv_state (w : Workload) (t : Nat) : Inv w t 0 t (state w t).levels := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨a, h1, h2, h3, h4, h5, p, h6, h7⟩ := drain_state w t ih
    simp only [state, step, time_state]
    refine inv_addAt _ (inv_tick h3 h4) (by omega) h2 (by omega) h5 ?_
    intro p' hp'
    have := level_le.2 (show _ ≤ 2 ^ (p + 1) by rw [two_pow_succ]; exact h7)
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h6

/-- There is at most one run on each level. -/
theorem one_per_level (w : Workload) (t : Nat) : ∀ l ∈ (state w t).levels, l.length ≤ 1 := by
  suffices ∀ ls i e, Inv w t i e ls → ∀ l ∈ ls, l.length ≤ 1 from this _ _ _ (inv_state w t)
  intro ls
  induction ls with
  | nil => simp
  | cons l ls ih =>
    intro i e h x hx
    match l, h with
    | [], h =>
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · exact ih _ _ h x hx
    | [r], ⟨a, l, _, _, _, _, _, _, h⟩ =>
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · exact ih _ _ h x hx

/-- Reads return the right answer. -/
theorem correct (w : Ops) (t k : Nat) :
    lookup (runs (state w t)) k = get (slice w 0 t) k := by
  suffices ∀ ls i e, Inv w t i e ls → lookup ls.flatten k = get (slice w 0 e) k from
    this _ _ _ (inv_state w t)
  intro ls
  induction ls with
  | nil => intro i e h; have h : e = 0 := h; subst h; rfl
  | cons l ls ih =>
    intro i e h
    match l, h with
    | [], h => exact ih _ _ h
    | [r], ⟨a, l, _, h2, h3, _, _, _, h⟩ =>
      have := ih _ _ h
      subst h2 h3
      rw [get_slice_add, Nat.zero_add]
      simp only [List.flatten_cons, List.cons_append, List.nil_append, lookup]
      omega

/-! ### Read and space depend only on the size at the last full merge, which was recent -/

/-- There's a multiple of `R` in any interval of length `R`. -/
theorem gap {R h t : Nat} (hR : 0 < R) (hg : ∀ s, h < s → s ≤ t → ¬ R ∣ s) : t < h + R := by
  apply Nat.lt_of_not_le
  intro hle
  have e := Nat.div_add_mod h R
  have m := Nat.mod_lt h hR
  apply hg (R * (h / R + 1)) _ _ ⟨_, rfl⟩
  · rw [Nat.mul_add]; omega
  · rw [Nat.mul_add]; omega

theorem inv_zero {w t i ls} (h : Inv w t i 0 ls) : ls.flatten = [] := by
  induction ls generalizing i with
  | nil => rfl
  | cons l ls ih =>
    match l, h with
    | [], h => exact ih (i := i + 1) h
    | [r], ⟨a, l, h1, h2, _⟩ => omega

/-- The oldest run contains everything up to time `h`. -/
theorem oldest {w t i e ls} (h : Inv w t i e ls) (he : 0 < e) :
    ∃ h, h ≤ e ∧ t < h + 2 ^ level (live w h) ∧
      ls.flatten.length + i ≤ level (live w h) + 1 ∧
      space ls.flatten ≤ live w h + (e - h) ∧
      (∀ r ∈ ls.flatten, r = slice w 0 h ∨ ∃ b l, h ≤ b ∧ b + l ≤ e ∧ r = slice w b l) ∧
      slice w 0 h ∈ ls.flatten := by
  induction ls generalizing i e with
  | nil => have h : e = 0 := h; omega
  | cons l ls ih =>
    match l, h with
    | [], h =>
      obtain ⟨x, h1, h2, h3, h4, h5, h6⟩ := ih (i := i + 1) h he
      exact ⟨x, h1, h2, by simp only [List.flatten_cons, List.nil_append]; omega, h4, h5, h6⟩
    | [r], ⟨a, l, g1, g2, g3, g4, _, g5, g6⟩ =>
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.length_cons, space,
        List.mem_cons]
      by_cases ha : a = 0
      · subst ha
        have hl : l = e := by omega
        subst hl
        have hlive : live w l = r.length := by rw [g3]; rfl
        have hnil := inv_zero g6
        refine ⟨l, Nat.le_refl _, ?_, ?_, ?_, ?_, .inl g3.symm⟩
        · rw [hlive, g4]; exact gap (Nat.two_pow_pos _) g5
        · rw [hnil, hlive, g4]; simp; omega
        · rw [hnil, hlive]; simp [space]
        · rw [hnil]
          intro r' hr
          simp only [List.not_mem_nil, or_false] at hr
          left; rw [hr, g3]
      · obtain ⟨x, h1, h2, h3, h4, h5, h6⟩ := ih g6 (by omega)
        have hlen := length_slice w a l
        rw [← g3] at hlen
        refine ⟨x, by omega, h2, by omega, by omega, ?_, .inr h6⟩
        rintro r' (rfl | hr)
        · exact .inr ⟨a, l, h1, by omega, g3⟩
        · rcases h5 r' hr with h | ⟨b, l', k1, k2, k3⟩
          · exact .inl h
          · exact .inr ⟨b, l', k1, by omega, k3⟩

/-- Let `h` be the time of the last full merge, and `n` be the size of the collection at that time.
That was at most `2n` operations ago, we have at most `log2(n) + O(1)` runs, and we store at most
`3n` entries. -/
theorem last_full_merge (w : Workload) (t : Nat) :
    ∃ h, h ≤ t ∧ t ≤ h + 2 * live w h ∧
      reads (state w t) ≤ level (live w h) + 1 ∧
      space (runs (state w t)) ≤ 3 * live w h := by
  by_cases ht : t = 0
  · subst ht
    exact ⟨0, by omega, by omega, by simp [reads, runs, state], by simp [runs, state, space]⟩
  · obtain ⟨h, h1, h2, h3, h4, -⟩ := oldest (inv_state w t) (by omega)
    have := level_bound (live w h)
    refine ⟨h, h1, by omega, h3, ?_⟩
    simp only [runs]; omega

/-- Reading a key takes `O(log2(n)^2)`, where `n` is the size of the collection at the last full
merge. -/
theorem lookupCost_last_full_merge (w : Workload) (t : Nat) :
    ∃ h, h ≤ t ∧ t ≤ h + 2 * live w h ∧
      lookupCost (runs (state w t)) ≤ (level (live w h) + 1) * (level (live w h) + 1) := by
  by_cases ht : t = 0
  · subst ht
    exact ⟨0, by omega, by omega, by simp [runs, state, lookupCost]⟩
  · obtain ⟨h, h1, h2, h3, -, h5, -⟩ := oldest (inv_state w t) (by omega)
    have := level_bound (live w h)
    refine ⟨h, h1, by omega, ?_⟩
    have hle := Lsm.lookupCost_le (rs := runs (state w t)) (j := level (live w h)) (by
      intro r hr
      rcases h5 r hr with rfl | ⟨b, l, k1, k2, rfl⟩
      · exact le_level _
      · have := length_slice w b l; omega)
    exact Nat.le_trans hle (Nat.mul_le_mul_right _ h3)

/-- If the collection never had more than `M` keys then `reads <= log2(M) + O(1)`. -/
theorem reads_le (w : Workload) (t M L : Nat) (hL : M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ t → live w s ≤ M) : reads (state w t) ≤ L + 1 := by
  obtain ⟨h, h1, -, h3, -⟩ := last_full_merge w t
  have := hM h h1
  have := level_le.2 (show live w h ≤ 2 ^ L by omega)
  omega

/-- If the collection never had more than `M` keys then we store at most `3M` entries. -/
theorem space_le (w : Workload) (t M : Nat) (hM : ∀ s, s ≤ t → live w s ≤ M) :
    space (runs (state w t)) ≤ 3 * M := by
  obtain ⟨h, h1, -, -, h4⟩ := last_full_merge w t
  have := hM h h1
  omega

/-- If the collection used to have `M` keys, but since time `t0` has had at most `n`, then after
another `2M` operations the bounds depend only on `n`. (Compare `KeepSmall.stuck_forever`.) -/
theorem recovers (w : Workload) (t0 t M n L : Nat) (hM : ∀ s, s ≤ t → live w s ≤ M)
    (hn : ∀ s, t0 ≤ s → s ≤ t → live w s ≤ n) (ht : t0 + 2 * M ≤ t) (hL : n ≤ 2 ^ L) :
    reads (state w t) ≤ L + 1 ∧ space (runs (state w t)) ≤ 3 * n := by
  obtain ⟨h, h1, h2, h3, h4⟩ := last_full_merge w t
  have := hM h h1
  have hh := hn h (by omega) h1
  have := level_le.2 (show live w h ≤ 2 ^ L by omega)
  exact ⟨by omega, by omega⟩

/-- We always need at least `n` entries. -/
theorem space_tight (w : Workload) (t : Nat) : live w t ≤ space (runs (state w t)) := by
  suffices ∀ ls i e, Inv w t i e ls → live w e ≤ space ls.flatten from this _ _ _ (inv_state w t)
  intro ls
  induction ls with
  | nil => intro i e h; have h : e = 0 := h; subst h; simp [live_zero]
  | cons l ls ih =>
    intro i e h
    match l, h with
    | [], h => exact ih _ _ h
    | [r], ⟨a, l, _, h2, h3, _, _, _, h⟩ =>
      have := ih _ _ h
      subst h2 h3
      have hm := length_slice_add w 0 a l
      rw [Nat.zero_add] at hm
      simp only [List.flatten_cons, List.cons_append, List.nil_append, space]
      simp only [live] at *
      omega

/-! ### Lag: O(n) -/

/-- If key `k` was deleted before time `d` and not touched since, then it can only still be in
storage if there hasn't been a full merge since time `d`, in which case the last full merge was less
than `2n` operations ago, where `n` is the size of the collection at that time. -/
theorem lag_last_full_merge (w : Ops) (d t k : Nat) (hdel : get (slice w 0 d) k = 0)
    (hunt : ∀ s, d ≤ s → s < t → (w s).key ≠ k) (hp : Present (runs (state w t)) k) :
    ∃ h, h < d ∧ t ≤ h + 2 * live w h := by
  obtain ⟨r, hr, hne⟩ := hp
  by_cases ht : t = 0
  · subst ht; simp [runs, state] at hr
  · obtain ⟨h, h1, h2, -, -, h5, -⟩ := oldest (inv_state w t) (by omega)
    have := level_bound (live w h)
    refine ⟨h, ?_, by omega⟩
    apply Nat.lt_of_not_le
    intro hle
    apply hne
    rcases h5 r hr with rfl | ⟨b, l, k1, k2, rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, h = d + m := ⟨h - d, by omega⟩
      rw [get_slice_add, hdel, get_slice_untouched]
      · rfl
      · intro s a b; exact hunt s (by omega) (by omega)
    · apply get_slice_untouched
      intro s a b; exact hunt s (by omega) (by omega)

/-- If key `k` was deleted before time `d` and not touched since, and the collection never had more
than `M` keys, then by time `d + 2M` it has been removed from storage. -/
theorem lag_le (w : Ops) (d t k M : Nat) (hdel : get (slice w 0 d) k = 0)
    (hunt : ∀ s, d ≤ s → s < t → (w s).key ≠ k) (hM : ∀ s, s ≤ t → live w s ≤ M)
    (ht : d + 2 * M ≤ t) : ¬ Present (runs (state w t)) k := by
  intro hp
  obtain ⟨h, h1, h2⟩ := lag_last_full_merge w d t k hdel hunt hp
  have := hM h (by omega)
  omega

/-! ### Write: O(log(n)) entries per operation -/

/-- If the collection never had more than `M` keys then we write `2*log2(M) + O(1)` entries
per operation. -/
theorem written_le (w : Workload) (t M L : Nat) (hL : M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ t → live w s ≤ M) : (state w t).written ≤ t * (2 * L + 3) := by
  suffices (state w t).written ≤ t + 2 * charges L t by
    have := charges_le L t
    have e : t * (2 * L + 3) = t + 2 * (t * (L + 1)) := by
      simp only [Nat.mul_add, Nat.mul_left_comm t 2]; omega
    omega
  induction t with
  | zero => simp [state]
  | succ t ih =>
    have ih := ih (fun s hs => hM s (by omega))
    obtain ⟨a, h1, h2, -, -, -, p, h6, h7⟩ := drain_state w t (inv_state w t)
    have hlen := length_slice_live w a (t + 1 - a)
    have ha : a + (t + 1 - a) = t + 1 := by omega
    rw [ha, ← h2] at hlen
    have := hM a (by omega)
    have := hM (t + 1) (by omega)
    have hc : (drain (w.merge (t + 1)) (t + 1) 0 (state w t).levels (slice w t 1)).1.length ≤ 2 * charge L (t + 1) := by
      by_cases hp : p ≤ L
      · have := le_charge hp h6; omega
      · have := le_charge (Nat.le_refl L) (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h6)
        omega
    simp only [state, step, time_state, charges]
    omega

/-- Every run that isn't merged at time `t` is from the last two thirds of history. -/
theorem recent {w t i a ls} (h : Inv w t i a ls) : a = 0 ∨ t ≤ 3 * a := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · exact .inl ha
  · obtain ⟨h, h1, h2, -⟩ := oldest h ha
    have := level_bound (live w h)
    have : live w h ≤ h := length_slice ..
    omega

theorem written_mono (w : Workload) (t d : Nat) :
    (state w t).written ≤ (state w (t + d)).written := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => rw [← Nat.add_assoc]; simp only [state, step]; omega

/-- Over a window of `W` operations starting at time `t0`, during which the collection never has
more than `n` keys, we write `2*log2(n) + O(1)` entries per operation, plus a constant that doesn't
depend on `W`. -/
theorem write_amp_le (w : Workload) (t0 n L : Nat) (hL : n ≤ 2 ^ L) :
    ∃ C, ∀ W, (∀ s, t0 ≤ s → s ≤ t0 + W → live w s ≤ n) →
      (state w (t0 + W)).written ≤ (state w t0).written + W * (2 * L + 3) + C := by
  -- by time 3*t0, every merge starts at time 0 or after t0
  refine ⟨(state w (3 * t0)).written + 2 * (3 * t0 * (L + 1)), ?_⟩
  intro W hn
  by_cases hW : W ≤ 2 * t0
  · have := written_mono w (t0 + W) (2 * t0 - W)
    rw [show t0 + W + (2 * t0 - W) = 3 * t0 by omega] at this
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, W = 2 * t0 + d := ⟨W - 2 * t0, by omega⟩
    rw [show t0 + (2 * t0 + d) = 3 * t0 + d by omega] at *
    suffices (state w (3 * t0 + d)).written ≤
        (state w (3 * t0)).written + d + 2 * charges L (3 * t0 + d) by
      have h1 := charges_le L (3 * t0 + d)
      rw [Nat.add_mul (3 * t0)] at h1
      have h2 : d * (2 * L + 3) = d + 2 * (d * (L + 1)) := by
        simp only [Nat.mul_add, Nat.mul_left_comm d 2]; omega
      rw [Nat.add_mul (2 * t0), h2]
      omega
    clear hW
    induction d with
    | zero => simp only [Nat.add_zero]; omega
    | succ d ih =>
      have ih := ih (fun s h1 h2 => hn s h1 (by omega))
      rw [← Nat.add_assoc] at hn ⊢
      generalize ht : 3 * t0 + d = t at *
      obtain ⟨a, h1, h2, h3, -, -, p, h6, h7⟩ := drain_state w t (inv_state w t)
      have hlen := length_slice_live w a (t + 1 - a)
      rw [show a + (t + 1 - a) = t + 1 by omega, ← h2] at hlen
      have ha : live w a ≤ n := by
        rcases recent h3 with rfl | hr
        · simp [live_zero]
        · exact hn a (by omega) (by omega)
      have := hn (t + 1) (by omega) (by omega)
      have hc : (drain (w.merge (t + 1)) (t + 1) 0 (state w t).levels (slice w t 1)).1.length ≤
          2 * charge L (t + 1) := by
        by_cases hp : p ≤ L
        · have := le_charge hp h6; omega
        · have := le_charge (Nat.le_refl L) (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h6)
          omega
      simp only [state, step, time_state, charges]
      omega

/-- If `2^v` divides `N` then we merge at least the last `2^v` operations. -/
theorem start_gap {w t N i a v ls} (h : Inv w t i a ls) (hq : Quiet N i ls) (ha : a < N)
    (hv : 2 ^ v ∣ N) : a + 2 ^ v ≤ N := by
  induction ls generalizing i with
  | nil =>
    have h : a = 0 := h
    have := Nat.le_of_dvd (by omega) hv
    omega
  | cons l ls ih =>
    match l, h with
    | [], h => exact ih (i := i + 1) h hq.2
    | [r], ⟨_, _, _, _, _, _, hp, _, _⟩ =>
      have hi : ¬ 2 ^ i ∣ N := by
        rcases hq.1 with h | h
        · simp at h
        · exact h
      have hvi : v < i := by
        apply Nat.lt_of_not_le
        intro hle
        exact hi (Nat.dvd_trans (Nat.pow_dvd_pow 2 hle) hv)
      have hd : 2 ^ v ∣ a :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (show v ≤ i - 1 by omega)) (hp (i - 1) (by omega))
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hv hd)
      omega

/-- While inserting, new keys can't be cancelled. -/
theorem length_pulse_insert (j q o a v : Nat) (ho : o < 2 ^ j)
    (hv : 2 ^ v ∣ 2 * 2 ^ j * q + o + 1) (hvj : v ≤ j) (ha : a + 2 ^ v ≤ 2 * 2 ^ j * q + o + 1) :
    2 ^ v ≤ (slice (pulse j) a (2 * 2 ^ j * q + o + 1 - a)).length := by
  have hpos := Nat.two_pow_pos v
  have hov : 2 ^ v ≤ o + 1 := by
    have hdq : 2 ^ v ∣ 2 * 2 ^ j * q := Nat.dvd_trans (Nat.pow_dvd_pow 2 hvj) ⟨2 * q, by
      rw [Nat.mul_comm 2, Nat.mul_assoc]⟩
    rw [Nat.add_assoc] at hv
    exact Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hdq).1 hv)
  obtain ⟨x, hx⟩ : ∃ x, o + 1 = x + 2 ^ v := ⟨o + 1 - 2 ^ v, by omega⟩
  apply length_ge (wf_slice ..) (q * 2 ^ j + x)
  intro k h1 h2
  have hnew := get_slice_consecutive (pulse j) (2 * 2 ^ j * q + x) (2 ^ v) (q * 2 ^ j + x) true (by
    intro y hy
    rw [Nat.add_assoc, pulse_insert j q (x + y) (by omega), Nat.add_assoc]) k
  rw [show 2 * 2 ^ j * q + o + 1 - a = (2 * 2 ^ j * q + x - a) + 2 ^ v by omega, get_slice_add,
    show a + (2 * 2 ^ j * q + x - a) = 2 * 2 ^ j * q + x by omega, hnew, if_pos ⟨h1, h2⟩,
    get_slice_untouched]
  · decide
  · intro s _ hs
    have hs : s < 2 * 2 ^ j * q + x := by omega
    obtain ⟨q', o', ho', hs'⟩ := pulse_cases j s
    have hkey : (pulse j s).key = q' * 2 ^ j + o' := by
      rcases hs' with rfl | rfl
      · rw [pulse_insert j q' o' ho']
      · rw [pulse_delete j q' o' ho']
    rw [hkey]
    rcases Nat.lt_trichotomy q' q with hq | rfl | hq
    · have := Nat.mul_le_mul_right (2 ^ j) (Nat.succ_le_of_lt hq)
      rw [Nat.succ_eq_add_one, Nat.add_mul] at this
      omega
    · rcases hs' with hs' | hs' <;> omega
    · have := Nat.mul_le_mul_left (2 * 2 ^ j) (Nat.succ_le_of_lt hq)
      rw [Nat.succ_eq_add_one, Nat.mul_add] at this
      rcases hs' with hs' | hs' <;> omega

theorem written_pulse_insert (j q o : Nat) (ho : o ≤ 2 ^ j) :
    2 * (state (pulse j) (2 * 2 ^ j * q)).written + charges j (2 * 2 ^ j * q + o) ≤
      2 * (state (pulse j) (2 * 2 ^ j * q + o)).written + charges j (2 * 2 ^ j * q) := by
  induction o with
  | zero => simp
  | succ o ih =>
    have ih := ih (by omega)
    obtain ⟨a, h1, h2, h3, h4, -⟩ :=
      drain_state (pulse j) (2 * 2 ^ j * q + o) (inv_state (pulse j) _)
    have hc := charge_le (L := j) (N := 2 * 2 ^ j * q + o + 1)
      (P := (drain ((plain (pulse j)).merge (2 * 2 ^ j * q + o + 1)) (2 * 2 ^ j * q + o + 1) 0
        (state (pulse j) (2 * 2 ^ j * q + o)).levels (slice (pulse j) (2 * 2 ^ j * q + o) 1)).1.length) (by
      intro v hvj hv
      rw [h2]
      exact length_pulse_insert j q o a v (by omega) hv hvj
        (start_gap h3 h4 (by omega) hv))
    rw [← Nat.add_assoc]
    simp only [state, step, time_state, charges]
    omega

/-- There is a workload where the collection never has more than `n = 2^j` keys, but over arbitrarily
long windows we write at least `log2(n)/4` entries per operation. -/
theorem write_amp_tight (j q : Nat) :
    (∀ t, live (pulse j) t ≤ 2 ^ j) ∧
    2 * 2 ^ j * q * (j + 1) ≤ 4 * (state (pulse j) (2 * 2 ^ j * q)).written := by
  refine ⟨live_pulse j, ?_⟩
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 := written_pulse_insert j q (2 ^ j) (Nat.le_refl _)
    have h2 := written_mono (pulse j) (2 * 2 ^ j * q + 2 ^ j) (2 ^ j)
    have e1 : 2 * 2 ^ j * q = 2 ^ j * (2 * q) := by rw [Nat.mul_comm 2, Nat.mul_assoc]
    have e2 : 2 * 2 ^ j * q + 2 ^ j = 2 ^ j * (2 * q + 1) := by rw [e1, Nat.mul_add]; omega
    have c1 : charges j (2 * 2 ^ j * q) = 2 * 2 ^ j * q * (j + 1) := by
      rw [e1]; exact charges_mul j j _ (Nat.le_refl _)
    have c2 : charges j (2 * 2 ^ j * q + 2 ^ j) = (2 * 2 ^ j * q + 2 ^ j) * (j + 1) := by
      rw [e2]; exact charges_mul j j _ (Nat.le_refl _)
    rw [c1, c2, Nat.add_mul] at h1
    have e3 : 2 * 2 ^ j * (q + 1) = 2 * 2 ^ j * q + 2 ^ j + 2 ^ j := by rw [Nat.mul_add]; omega
    rw [e3]
    simp only [Nat.add_mul] at *
    omega

/-! ### If nothing cancels, we behave the same as algorithm 1 -/

theorem drain_stop {mg N i ls c} (h : ¬ 2 ^ i ∣ N) : drain mg N i ls c = (c, ls) := by
  cases ls with
  | nil => rfl
  | cons l ls => simp [drain, h]

theorem same_drain {w T N i e ls} (hw : Full w T) (h : RunCount.Inv w i e ls)
    (hN : e + 2 ^ i = N) (hT : N ≤ T) :
    let d := drain (w.merge N) N i (RunCount.toLists ls) (slice w e (2 ^ i))
    ∃ p, i ≤ p ∧ d.1.length = 2 ^ p ∧ (∀ k, 2 ^ k ∣ N → 2 ^ k ≤ 2 ^ p) ∧
      addAt (p - i) d.1 d.2 = RunCount.toLists (RunCount.push (w.merge N) ls (slice w e (2 ^ i))).1 := by
  induction ls generalizing i e with
  | nil =>
    have h : e = 0 := h
    subst h
    have hlen := hw i 0 (Nat.dvd_zero _) (by omega)
    refine ⟨i, Nat.le_refl _, hlen, ?_, by simp [drain, addAt, RunCount.toLists, RunCount.push]⟩
    intro k hk
    have := Nat.le_of_dvd (by have := Nat.two_pow_pos i; omega) hk
    omega
  | cons l ls ih =>
    have hd := RunCount.inv_dvd h
    have hdN : 2 ^ i ∣ N := hN ▸ Nat.dvd_add hd (Nat.dvd_refl _)
    have hpos := Nat.two_pow_pos i
    have hp := two_pow_succ i
    cases l with
    | none =>
      have h : RunCount.Inv w (i + 1) e ls := h
      have hlen := hw i e hd (by omega)
      have hstop : ¬ 2 ^ (i + 1) ∣ N := by
        intro hdvd
        rw [← hN] at hdvd
        have := Nat.le_of_dvd hpos ((Nat.dvd_add_right (RunCount.inv_dvd h)).1 hdvd)
        omega
      refine ⟨i, Nat.le_refl _, ?_, ?_, ?_⟩
      · simp [RunCount.toLists, drain, mergeAll, hdN, drain_stop hstop, hlen]
      · intro k hk
        apply Nat.pow_le_pow_right (by omega)
        apply Nat.le_of_not_lt
        intro hlt
        exact hstop (Nat.dvd_trans (Nat.pow_dvd_pow 2 hlt) hk)
      · simp [RunCount.toLists, drain, mergeAll, hdN, drain_stop hstop, addAt, RunCount.push]
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      subst hN
      obtain ⟨p, h1, h2, h3, h4⟩ := ih h (by omega)
      have hm : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by omega
      rw [hm] at h2 h4
      have hpi : p - i = p - (i + 1) + 1 := by omega
      refine ⟨p, by omega, ?_, h3, ?_⟩
      · simpa [RunCount.toLists, drain, mergeAll, hdN, merge_slice] using h2
      · rw [hpi]
        simpa [RunCount.toLists, drain, mergeAll, hdN, merge_slice, addAt, RunCount.push] using h4

theorem same_state {w T t} (hw : Full w T) (ht : t ≤ T) :
    (state w t).levels = RunCount.toLists (RunCount.state w t).levels := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨p, -, h2, -, h4⟩ := same_drain hw (RunCount.inv_state w t) (N := t + 1) (by simp) ht
    rw [Nat.pow_zero] at h2 h4
    simp only [state, step, time_state, ih (by omega), RunCount.state, RunCount.step]
    rw [h2, level_two_pow]
    exact h4

/-- After inserting `n = 2^j - 1` keys we have `log2(n+1)` runs. -/
theorem reads_tight (j : Nat) : reads (state insertOnly (2 ^ j - 1)) = j := by
  rw [reads, runs, same_state (full_insertOnly _) (Nat.le_refl _), RunCount.flatten_toLists]
  exact RunCount.reads_tight insertOnly j

/-- After inserting `n = 2^j` keys we have written at least `log2(n)/2` entries per operation. -/
theorem written_tight (j : Nat) : 2 ^ j * (j + 1) ≤ 2 * (state insertOnly (2 ^ j)).written := by
  rw [← charges_eq j j (Nat.le_refl _)]
  generalize 2 ^ j = t
  induction t with
  | zero => simp [charges]
  | succ t ih =>
    obtain ⟨p, -, h2, h3, -⟩ := same_drain (full_insertOnly (t + 1))
      (RunCount.inv_state insertOnly t) (N := t + 1) (by simp) (Nat.le_refl _)
    rw [Nat.pow_zero] at h2
    have := charge_le (L := j) (fun i _ hd => h3 i hd)
    simp only [state, step, time_state, charges, same_state (full_insertOnly t) (Nat.le_refl _)]
    omega

theorem mem_drain {mg w t N i e ls c} {r : Run} (h : Inv w t i e ls) (hr : r ∈ ls.flatten)
    (hd : ¬ 2 ^ level r.length ∣ N) : r ∈ (drain mg N i ls c).2.flatten := by
  induction ls generalizing i e c with
  | nil => simp at hr
  | cons l ls ih =>
    by_cases hi : 2 ^ i ∣ N
    · simp only [drain, if_pos hi, List.flatten_cons, List.nil_append]
      match l, h with
      | [], h => exact ih (i := i + 1) h hr
      | [x], ⟨a, l, _, _, _, g4, _, _, g6⟩ =>
        simp only [List.flatten_cons, List.cons_append, List.nil_append, List.mem_cons] at hr
        rcases hr with rfl | hr
        · rw [g4] at hd; exact absurd hi hd
        · exact ih g6 hr
    · rw [drain_stop hi]; exact hr

theorem mem_addAt {r : Run} (j : Nat) (m : Run) (ls : Levels) (hr : r ∈ ls.flatten) :
    r ∈ (addAt j m ls).flatten := by
  induction ls generalizing j with
  | nil => simp at hr
  | cons l ls ih =>
    cases j with
    | zero => simp only [addAt, List.flatten_cons, List.cons_append] at *; simp [hr]
    | succ j =>
      simp only [addAt, List.flatten_cons, List.mem_append] at *
      rcases hr with hr | hr
      · exact .inl hr
      · exact .inr (ih j hr)

/-- If nothing cancels before time `2^j` then the run created at time `2^j` stays until time
`2^(j+1)`. -/
theorem oldest_stays {w : Workload} {j t : Nat} (hw : Full w (2 ^ j)) (h1 : 2 ^ j ≤ t)
    (h2 : t < 2 ^ (j + 1)) : slice w 0 (2 ^ j) ∈ runs (state w t) := by
  have hp := Nat.two_pow_pos j
  have hlen := hw j 0 (Nat.dvd_zero _) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, t = 2 ^ j + m := ⟨t - 2 ^ j, by omega⟩
  clear h1
  induction m with
  | zero =>
    rw [Nat.add_zero, runs, same_state hw (Nat.le_refl _), RunCount.flatten_toLists]
    have := (RunCount.largest (i := 0) j (RunCount.inv_state w (2 ^ j))
      (by simp) (by simp; omega)).1
    rwa [Nat.zero_add] at this
  | succ m ih =>
    have hnd : ¬ 2 ^ j ∣ 2 ^ j + m + 1 := by
      intro hd
      rw [Nat.add_assoc] at hd
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (Nat.dvd_refl _)).1 hd)
      rw [two_pow_succ] at h2; omega
    rw [← Nat.add_assoc]
    simp only [runs, state, step, time_state]
    apply mem_addAt
    exact mem_drain (inv_state _ _) (ih (by omega)) (by rw [hlen, level_two_pow]; exact hnd)

/-- There is a workload where a key is deleted at time `d = 2^j`, when the collection contains
`2^j` keys, but stays in storage until time `d + 2^j`. -/
theorem lag_tight (j t : Nat) (h1 : 2 ^ j < t) (h2 : t < 2 ^ (j + 1)) :
    live (insertThenDelete (2 ^ j)) (2 ^ j) = 2 ^ j ∧
    get (slice (insertThenDelete (2 ^ j)) 0 t) 0 = 0 ∧
    Present (runs (state (insertThenDelete (2 ^ j)) t)) 0 := by
  have hp := Nat.two_pow_pos j
  have hfull : Full (insertThenDelete (2 ^ j)) (2 ^ j) := fun i b _ h => by
    rw [insertThenDelete_prefix _ _ _ h, length_insertOnly]
  refine ⟨hfull j 0 (Nat.dvd_zero _) (by omega), get_insertThenDelete_after _ _ hp h1, ?_⟩
  refine ⟨_, oldest_stays hfull (by omega) h2, ?_⟩
  rw [get_insertThenDelete_before _ _ hp (Nat.le_refl _)]
  decide

/-- There is a workload where the collection has `2^j` keys at the time of the last full merge and
currently has at most one key, but we store at least `2^j` entries. -/
theorem space_amp_tight (j : Nat) :
    (∀ s, live (pulse j) s ≤ 2 ^ j) ∧
    live (pulse j) (2 ^ j) = 2 ^ j ∧
    live (pulse j) (2 ^ (j + 1) - 1) ≤ 1 ∧
    slice (pulse j) 0 (2 ^ j) ∈ runs (state (pulse j) (2 ^ (j + 1) - 1)) ∧
    2 ^ j ≤ space (runs (state (pulse j) (2 ^ (j + 1) - 1))) := by
  have hp := Nat.two_pow_pos j
  have hs := two_pow_succ j
  have hfull : Full (pulse j) (2 ^ j) := fun i b hd h => by
    apply length_pulse j i b _ hd
    have : 2 ^ i ≤ 2 ^ j := by omega
    exact (Nat.pow_le_pow_iff_right (a := 2) (by decide)).1 this
  have hlen := hfull j 0 (Nat.dvd_zero _) (by omega)
  have hmem := oldest_stays hfull (t := 2 ^ (j + 1) - 1) (by omega) (by omega)
  refine ⟨live_pulse j, hlen, ?_, hmem, ?_⟩
  · apply length_le (wf_slice ..) (2 ^ j - 1) 1
    intro k hk
    rw [show 2 ^ (j + 1) - 1 = 2 ^ j + (2 ^ j - 1) by omega, get_slice_add,
      get_slice_consecutive _ 0 _ 0 true (by
        intro i hi; have := pulse_insert j 0 i hi; simpa using this),
      get_slice_consecutive _ (0 + 2 ^ j) _ 0 false (by
        intro i hi; have := pulse_delete j 0 i (by omega); simpa using this)] at hk
    simp only [Op.count] at hk
    generalize 2 ^ j = B at *
    grind
  · have : ∀ rs : List Run, ∀ r ∈ rs, r.length ≤ space rs := by
      intro rs
      induction rs with
      | nil => simp
      | cons x rs ih =>
        intro r hr
        simp only [space]
        rcases List.mem_cons.1 hr with rfl | hr
        · omega
        · have := ih r hr; omega
    have := this _ _ hmem
    omega

/-- After inserting `n = 2^j - 1` keys, reading a key takes `log2(n+1)^2 / 2`. -/
theorem lookupCost_tight (j : Nat) :
    2 * lookupCost (runs (state insertOnly (2 ^ j - 1))) = j * (j + 1) := by
  rw [runs, same_state (full_insertOnly _) (Nat.le_refl _), RunCount.flatten_toLists]
  exact RunCount.lookupCost_insertOnly j

/-! ### An equivalent description without levels -/

/-- Merge the oldest run that has at most `2^i` keys, for some `2^i` that divides `N`, with all newer
runs (including the new run `c`). `rs` is ordered from oldest to newest. -/
def collapse (mg : Run → Run → Run) (N : Nat) : List Run → Run → List Run
  | [], c => [c]
  | r :: rs, c =>
    if 2 ^ level r.length ∣ N then [(r :: rs).foldr mg c] else r :: collapse mg N rs c

theorem level_dvd {s N : Nat} : 2 ^ level s ∣ N ↔ ∃ i, 2 ^ i ∣ N ∧ s ≤ 2 ^ i := by
  constructor
  · intro h; exact ⟨_, h, le_level s⟩
  · rintro ⟨i, h1, h2⟩
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (level_le.2 h2)) h1

/-- The runs after `t` operations, ordered from oldest to newest. -/
def listState (w : Workload) : Nat → List Run
  | 0 => []
  | t + 1 => collapse (w.merge (t + 1)) (t + 1) (listState w t) (slice w t 1)

theorem collapse_snoc {mg N xs r c} (hr : 2 ^ level r.length ∣ N) :
    collapse mg N (xs ++ [r]) c = collapse mg N xs (mg r c) := by
  induction xs with
  | nil => simp [collapse, hr]
  | cons x xs ih =>
    simp only [List.cons_append, collapse]
    split
    · simp
    · rw [ih]

theorem collapse_none {mg N xs c} (h : ∀ r ∈ xs, ¬ 2 ^ level r.length ∣ N) :
    collapse mg N xs c = xs ++ [c] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [collapse, if_neg (h x List.mem_cons_self), List.cons_append]
    rw [ih fun r hr => h r (List.mem_cons_of_mem _ hr)]

theorem run_level {w t i e ls r} (h : Inv w t i e ls) (hr : r ∈ ls.flatten) :
    i ≤ level r.length := by
  induction ls generalizing i e with
  | nil => simp at hr
  | cons l ls ih =>
    match l, h with
    | [], h => have := ih (i := i + 1) h hr; omega
    | [x], ⟨a, l, _, _, _, g4, _, _, g6⟩ =>
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.mem_cons] at hr
      rcases hr with rfl | hr
      · omega
      · have := ih g6 hr; omega

theorem collapse_drain {mg w t N i e ls c} (h : Inv w t i e ls) :
    collapse mg N ls.flatten.reverse c =
      (drain mg N i ls c).2.flatten.reverse ++ [(drain mg N i ls c).1] := by
  induction ls generalizing i e c with
  | nil => rfl
  | cons l ls ih =>
    by_cases hd : 2 ^ i ∣ N
    · simp only [drain, if_pos hd]
      match l, h with
      | [], h =>
        simpa [mergeAll] using ih (i := i + 1) (c := c) h
      | [r], ⟨a, l, _, _, _, g4, _, _, g6⟩ =>
        have := ih (c := mg r c) g6
        simp only [List.flatten_cons, List.cons_append, List.nil_append, List.reverse_cons,
          mergeAll, List.foldl_cons, List.foldl_nil]
        rw [collapse_snoc (by rw [g4]; exact hd), this]
    · rw [drain_stop hd]
      apply collapse_none
      intro r hr hdr
      rw [List.mem_reverse] at hr
      exact hd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (run_level h hr)) hdr)

theorem flatten_addAt {m i ls} (j : Nat) (hj : level m.length = i + j) (hab : Above m i ls) :
    (addAt j m ls).flatten = m :: ls.flatten := by
  induction ls generalizing i j with
  | nil =>
    induction j generalizing i with
    | zero => rfl
    | succ j ih => simpa [addAt] using ih (i := i + 1) (by omega) trivial
  | cons l ls ih =>
    have hl : l = [] := by
      rcases hab.1 with h | h
      · exact h
      · omega
    subst hl
    cases j with
    | zero => rfl
    | succ j => simpa [addAt] using ih (i := i + 1) j (by omega) hab.2

/-- Both descriptions always have exactly the same runs. -/
theorem listState_eq (w : Workload) (t : Nat) :
    listState w t = (runs (state w t)).reverse := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨a, -, -, -, -, h5, -⟩ := drain_state w t (inv_state w t)
    have h := collapse_drain (mg := w.merge (t + 1)) (N := t + 1) (c := slice w t 1) (inv_state w t)
    simp only [runs] at ih
    simp only [listState, ih, h, runs, state, step, time_state]
    rw [flatten_addAt (i := 0) _ (by omega) h5]
    simp

end Lsm.Clock

import Lsm.RunCount

/-!
Algorithm 2: whenever a level has two runs, merge them. If the result has at most `2^i` keys then it
stays on level `i`, otherwise move it to level `i+1`.
-/

namespace Lsm.KeepSmall

open RunCount (Levels)

/-- Add a run to the first level (level `i`).
Returns the new levels and the number of entries written. -/
def push (mg : Run → Run → Run) : Nat → Levels → Run → Levels × Nat
  | _, [], c => ([some c], 0)
  | _, none :: ls, c => (some c :: ls, 0)
  | i, some r :: ls, c =>
    let m := mg r c
    if m.length ≤ 2 ^ i then (some m :: ls, m.length)
    else
      let (ls', cost) := push mg (i + 1) ls m
      (none :: ls', m.length + cost)

structure State where
  /-- Newest level first. -/
  levels : Levels := []
  /-- Total entries written so far. -/
  written : Nat := 0

def step (mg : Run → Run → Run) (s : State) (c : Run) : State :=
  let (levels, cost) := push mg 0 s.levels c
  { levels, written := s.written + 1 + cost }

/-- The state after `t` operations. -/
def state (w : Workload) : Nat → State
  | 0 => {}
  | t + 1 => step (w.merge (t + 1)) (state w t) (slice w t 1)

def runs (s : State) : List Run := s.levels.filterMap id

def reads (s : State) : Nat := (runs s).length

/-! ### Every run is a slice -/

/-- Does a run that starts at time `a` contain leftovers from before time `t0`? -/
def stale (t0 a : Nat) : Nat := if 0 < a ∧ a < t0 then 1 else 0

/-- `ls` are the levels from `i` onwards, and they cover operations `[0, e)`.
`s` counts stale runs, weighted by the distance to level `T`. -/
def Cover (w : Workload) (t0 T : Nat) : Nat → Nat → Levels → Nat → Prop
  | _, e, [], s => e = 0 ∧ s = 0
  | i, e, none :: ls, s => Cover w t0 T (i + 1) e ls s
  | i, e, some r :: ls, s => ∃ a s', a < e ∧ r = slice w a (e - a) ∧
      Cover w t0 T (i + 1) a ls s' ∧ s = s' + stale t0 a * (T - i)

/-- Each level has at most `2^i` keys. -/
def Small : Nat → Levels → Prop
  | _, [] => True
  | i, none :: ls => Small (i + 1) ls
  | i, some r :: ls => r.length ≤ 2 ^ i ∧ Small (i + 1) ls

/-- Each entry saves up enough to pay for moving to level `K`. -/
def potential (K : Nat) : Nat → Levels → Nat
  | _, [] => 0
  | i, none :: ls => potential K (i + 1) ls
  | i, some r :: ls => 3 * ((K - i) * r.length) + potential K (i + 1) ls

/-- How much a run arriving at level `i` has saved up. -/
def credit (K i len : Nat) : Nat := if i ≤ K then 3 * ((K - i) * len) + 3 * len else 0

theorem push_length_pos (mg i ls c) : 1 ≤ (push mg i ls c).1.length := by
  cases ls with
  | nil => simp [push]
  | cons l ls =>
    cases l with
    | none => simp [push]
    | some r => simp only [push]; split <;> simp

/-- All the bookkeeping for a single operation.
Only stale runs can go past level `K`. `D` pays for that. -/
theorem push_cover {w t0 T N K D i e ls c s} (h : Cover w t0 T i e ls s) (he : e < N)
    (hc : c = slice w e (N - e)) :
    ∃ s', Cover w t0 T i N (push (w.merge N) i ls c).1 s' ∧
      (t0 ≤ N → (∀ a, a ≤ N → a = 0 ∨ t0 ≤ a → 2 * live w a ≤ 2 ^ K) → Small i ls →
        2 ^ i ≤ 2 * c.length → c.length ≤ 2 ^ i → i + (push (w.merge N) i ls c).1.length ≤ T →
        2 ^ T ≤ D → (K < i → stale t0 e = 1) →
        (push (w.merge N) i ls c).2 + potential K i (push (w.merge N) i ls c).1 + D * s' ≤
          potential K i ls + D * s + credit K i c.length + D * (stale t0 e * (T - i + 1))) := by
  have hst : ∀ a, stale t0 a = 0 ∨ stale t0 a = 1 := by
    intro a; unfold stale; split <;> simp
  induction ls generalizing i e c s with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, ⟨0, 0, he, hc, ⟨rfl, rfl⟩, rfl⟩, ?_⟩
    intros
    have h0 : stale t0 0 = 0 := by simp [stale]
    simp only [push, potential, credit, h0, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    split
    · omega
    · simp [show K - i = 0 by omega]
  | cons l ls ih =>
    cases l with
    | none =>
      refine ⟨_, ⟨e, s, he, hc, h, rfl⟩, ?_⟩
      intros
      have : D * (stale t0 e * (T - i)) ≤ D * (stale t0 e * (T - i + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      simp only [push, potential, credit, Nat.mul_add D]
      split
      · omega
      · rw [show K - i = 0 by omega]; simp; omega
    | some r =>
      obtain ⟨a, sr, ha, rfl, hrest, rfl⟩ := h
      have hm : w.merge N (slice w a (e - a)) c = slice w a (N - a) := by
        rw [hc]; exact merge_slice_to w (by omega) (by omega)
      have hlen := w.length_merge N (slice w a (e - a)) c
      have hx := Nat.mul_le_mul_left (K - i) hlen
      rw [Nat.mul_add] at hx
      -- how we pay for this merge
      have pay : Small i (some (slice w a (e - a)) :: ls) → 2 ^ i ≤ 2 * c.length →
          c.length ≤ 2 ^ i → i + 1 ≤ T → 2 ^ T ≤ D → (K < i → stale t0 e = 1) →
          (w.merge N (slice w a (e - a)) c).length + 3 * ((K - i) * c.length) ≤
            credit K i c.length + D * (stale t0 e * (T - i + 1)) := by
        intro hs hc1 hc2 hT hD hK
        have hr := hs.1
        simp only [credit]
        split
        · omega
        · rw [hK (by omega), show K - i = 0 by omega, Nat.one_mul, Nat.mul_add]
          have : 2 ^ (i + 1) ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) hT
          rw [two_pow_succ] at this
          simp; omega
      simp only [push]
      split
      · refine ⟨_, ⟨a, sr, by omega, hm, hrest, rfl⟩, ?_⟩
        intro _ _ hs hc1 hc2 hT hD hK
        have := pay hs hc1 hc2 (by simp only [List.length_cons] at hT; omega) hD hK
        simp only [potential]
        omega
      · rename_i hfit
        obtain ⟨s', g1, g2⟩ := ih (i := i + 1) hrest (by omega) hm
        refine ⟨s', g1, ?_⟩
        intro ht0 hn hs hc1 hc2 hT hD hK
        have hpos := push_length_pos (w.merge N) (i + 1) ls (w.merge N (slice w a (e - a)) c)
        simp only [List.length_cons] at hT
        have hpay := pay hs hc1 hc2 (by omega) hD hK
        have hr := hs.1
        have hp := two_pow_succ i
        -- if we're past level K then this run must have been stale
        have hstale : K < i + 1 → stale t0 a = 1 := by
          intro hKi
          unfold stale
          apply if_pos
          apply Decidable.byContradiction
          intro hc
          have h1 := hn a (by omega) (by omega)
          have h2 := hn N (Nat.le_refl _) (by omega)
          have h3 := length_slice_live w a (N - a)
          rw [show a + (N - a) = N by omega, ← hm] at h3
          have : 2 ^ K ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have g2 := g2 ht0 hn hs.2 (by omega) (by omega) (by omega) hD hstale
        rw [show T - (i + 1) + 1 = T - i by omega] at g2
        simp only [potential, Nat.mul_add D]
        by_cases hKi : i + 1 ≤ K
        · simp only [credit, if_pos hKi] at g2
          have e : K - i = K - (i + 1) + 1 := by omega
          simp only [e, Nat.add_mul, Nat.one_mul] at hx hpay ⊢
          omega
        · simp only [credit, if_neg hKi] at g2
          omega

/-! ### The number of levels -/

theorem push_levels {w t0 T N L K i e ls c s} (h : Cover w t0 T i e ls s) (he : e < N)
    (hc : c = slice w e (N - e)) (hL : live w N ≤ 2 ^ L) (hi : ∀ p, i = p + 1 → 2 ^ p < c.length)
    (hK : i + ls.length ≤ K) (hLK : L + 1 ≤ K) :
    i + (push (w.merge N) i ls c).1.length ≤ K := by
  induction ls generalizing i e c s with
  | nil =>
    obtain ⟨rfl, -⟩ := h
    simp only [push, List.length_cons, List.length_nil]
    cases i with
    | zero => omega
    | succ p =>
      have := hi p rfl
      rw [hc] at this
      have : 2 ^ p < 2 ^ L := Nat.lt_of_lt_of_le this hL
      have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 this
      omega
  | cons l ls ih =>
    cases l with
    | none => simpa [push] using hK
    | some r =>
      obtain ⟨a, sr, ha, rfl, hrest, -⟩ := h
      have hm : w.merge N (slice w a (e - a)) c = slice w a (N - a) := by
        rw [hc]; exact merge_slice_to w (by omega) (by omega)
      simp only [push]
      split
      · simpa using hK
      · rename_i hfit
        have := ih (i := i + 1) hrest (by omega) hm
          (by intro p hp; have : i = p := by omega
              subst this; omega)
          (by simp only [List.length_cons] at hK; omega)
        simp only [List.length_cons]; omega

theorem cover_state (w : Workload) (t0 T t : Nat) : ∃ s, Cover w t0 T 0 t (state w t).levels s := by
  induction t with
  | zero => exact ⟨0, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨s, h⟩ := ih
    obtain ⟨s', h', -⟩ := push_cover (N := t + 1) (K := 0) (D := 0) (c := slice w t 1) h (by omega)
      (by rw [show t + 1 - t = 1 by omega])
    exact ⟨s', h'⟩

/-- Over a window during which the collection never has more than `2^L` keys, we don't go past
level `L` unless we were already past it. -/
theorem levels_window (w : Workload) (t0 L W K : Nat) (hK : (state w t0).levels.length ≤ K)
    (hLK : L + 1 ≤ K) (hn : ∀ s, t0 ≤ s → s ≤ t0 + W → live w s ≤ 2 ^ L) :
    (state w (t0 + W)).levels.length ≤ K := by
  induction W with
  | zero => exact hK
  | succ W ih =>
    have ih := ih (fun s h1 h2 => hn s h1 (by omega))
    obtain ⟨s, h⟩ := cover_state w 0 0 (t0 + W)
    have := push_levels (N := t0 + W + 1) (c := slice w (t0 + W) 1) h (by omega)
      (by rw [show t0 + W + 1 - (t0 + W) = 1 by omega]) (hn _ (by omega) (by omega))
      (by intro p hp; omega) (by omega) hLK
    rw [← Nat.add_assoc]
    simp only [state, step]; omega

theorem levels_le (w : Workload) (t M L : Nat) (hL : M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ t → live w s ≤ M) : (state w t).levels.length ≤ L + 1 := by
  have := levels_window w 0 L t (L + 1) (by simp [state]) (Nat.le_refl _)
    (fun s _ h => Nat.le_trans (hM s (by omega)) hL)
  rwa [Nat.zero_add] at this

/-! ### Correctness -/

/-- Reads return the right answer. -/
theorem correct (w : Ops) (t k : Nat) :
    lookup (runs (state w t)) k = get (slice w 0 t) k := by
  suffices ∀ ls i e s, Cover w 0 0 i e ls s → lookup (ls.filterMap id) k = get (slice w 0 e) k by
    obtain ⟨s, h⟩ := cover_state w 0 0 t
    exact this _ _ _ _ h
  intro ls
  induction ls with
  | nil => intro i e s h; obtain ⟨rfl, -⟩ := h; rw [slice_zero]; rfl
  | cons l ls ih =>
    intro i e s h
    cases l with
    | none => exact ih _ _ _ h
    | some r =>
      obtain ⟨a, s', ha, rfl, h, -⟩ := h
      have := ih _ _ _ h
      have e2 := get_slice_add w 0 a (e - a) k
      rw [show a + (e - a) = e by omega, Nat.zero_add] at e2
      simp only [List.filterMap_cons, id, lookup]; omega

/-! ### Read: O(log(n_max)) runs, O(log(n_max)^2) keys -/

/-- If the collection never had more than `M` keys then `reads <= log2(M) + O(1)`. -/
theorem reads_le (w : Workload) (t M L : Nat) (hL : M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ t → live w s ≤ M) : reads (state w t) ≤ L + 1 :=
  Nat.le_trans (List.length_filterMap_le ..) (levels_le w t M L hL hM)

theorem small_push {mg i ls c} (hmg : ∀ r c, (mg r c).length ≤ r.length + c.length)
    (h : Small i ls) (hc : c.length ≤ 2 ^ i) : Small i (push mg i ls c).1 := by
  induction ls generalizing i c with
  | nil => exact ⟨hc, trivial⟩
  | cons l ls ih =>
    cases l with
    | none => exact ⟨hc, h⟩
    | some r =>
      simp only [push]
      split
      · rename_i hm; exact ⟨hm, h.2⟩
      · refine ih (i := i + 1) h.2 ?_
        have := hmg r c
        have := h.1
        rw [two_pow_succ]; omega

theorem small_state (w : Workload) (t : Nat) : Small 0 (state w t).levels := by
  induction t with
  | zero => trivial
  | succ t ih => exact small_push (w.length_merge _) ih (by simp [length_slice_one])

theorem small_run {i ls r} (h : Small i ls) (hr : some r ∈ ls) : r.length < 2 ^ (i + ls.length) := by
  induction ls generalizing i with
  | nil => simp at hr
  | cons l ls ih =>
    have e : i + (l :: ls).length = i + 1 + ls.length := by simp only [List.length_cons]; omega
    rw [e]
    rcases List.mem_cons.1 hr with rfl | hr'
    · have h1 := h.1
      have : 2 ^ i < 2 ^ (i + 1 + ls.length) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    · cases l with
      | none => exact ih (i := i + 1) h hr'
      | some x => exact ih h.2 hr'

/-- If the collection never had more than `M` keys then reading a key takes `O(log2(M)^2)`. -/
theorem lookupCost_le (w : Workload) (t M L : Nat) (hL : M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ t → live w s ≤ M) : lookupCost (runs (state w t)) ≤ (L + 1) * (L + 2) := by
  have hlev := levels_le w t M L hL hM
  have h1 := reads_le w t M L hL hM
  have h2 := Lsm.lookupCost_le (rs := runs (state w t)) (j := L + 1) (by
    intro r hr
    obtain ⟨o, ho, hs⟩ := List.mem_filterMap.1 hr
    simp only [id] at hs
    subst hs
    have := small_run (small_state w t) ho
    have : 2 ^ (0 + (state w t).levels.length) ≤ 2 ^ (L + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega)
  exact Nat.le_trans h2 (Nat.mul_le_mul_right _ h1)

/-! ### Space: O(n_max) -/

theorem space_small {i ls} (h : Small i ls) :
    space (ls.filterMap id) + 2 ^ i ≤ 2 ^ (i + ls.length) := by
  induction ls generalizing i with
  | nil => simp [space]
  | cons l ls ih =>
    have e : i + (l :: ls).length = i + 1 + ls.length := by simp only [List.length_cons]; omega
    rw [e]
    cases l with
    | none =>
      have h2 := ih (i := i + 1) h
      rw [two_pow_succ] at h2
      simp only [List.filterMap_cons, id]; omega
    | some r =>
      have h1 := h.1
      have h2 := ih h.2
      rw [two_pow_succ] at h2
      simp only [List.filterMap_cons, id, space]; omega

/-- If the collection never had more than `M` keys then, rounding `M` up to `2^L`,
we store less than `2 * 2^L` entries. -/
theorem space_le (w : Workload) (t M L : Nat) (hL : M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ t → live w s ≤ M) : space (runs (state w t)) < 2 ^ (L + 1) := by
  have h1 := space_small (small_state w t)
  have h2 := levels_le w t M L hL hM
  have h3 : 2 ^ (0 + (state w t).levels.length) ≤ 2 ^ (L + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  simp only [Nat.pow_zero] at h1
  simp only [runs]; omega

/-! ### Write: O(log(n)) entries per operation -/

/-- Over a window of `W` operations starting at time `t0`, during which the collection never has
more than `n` keys, we write `O(log2(n))` entries per operation, plus a constant that doesn't depend
on `W`. -/
theorem write_amp_le (w : Workload) (t0 n L : Nat) (hL : 2 * n ≤ 2 ^ L) :
    ∃ C, ∀ W, (∀ s, t0 ≤ s → s ≤ t0 + W → live w s ≤ n) →
      (state w (t0 + W)).written ≤ (state w t0).written + W * (3 * L + 4) + C := by
  generalize hT : (state w t0).levels.length + L + 1 = T
  obtain ⟨s0, h0⟩ := cover_state w t0 T t0
  refine ⟨potential L 0 (state w t0).levels + 2 ^ T * s0, ?_⟩
  intro W hn
  suffices ∃ s, Cover w t0 T 0 (t0 + W) (state w (t0 + W)).levels s ∧
      (state w (t0 + W)).written + potential L 0 (state w (t0 + W)).levels + 2 ^ T * s ≤
        (state w t0).written + potential L 0 (state w t0).levels + 2 ^ T * s0 + W * (3 * L + 4) by
    obtain ⟨s, -, h⟩ := this; omega
  induction W with
  | zero => exact ⟨s0, h0, by simp⟩
  | succ W ih =>
    obtain ⟨s, hs, hw⟩ := ih (fun s h1 h2 => hn s h1 (by omega))
    have hlev := levels_window w t0 L (W + 1) T (by omega) (by omega)
      (fun s h1 h2 => by have := hn s h1 h2; omega)
    rw [← Nat.add_assoc] at hlev ⊢
    simp only [state, step] at hlev
    obtain ⟨s', h', hcost⟩ := push_cover (N := t0 + W + 1) (K := L) (D := 2 ^ T)
      (c := slice w (t0 + W) 1) hs (by omega)
      (by rw [show t0 + W + 1 - (t0 + W) = 1 by omega])
    refine ⟨s', h', ?_⟩
    have hcost := hcost (by omega)
      (by intro a h1 h2
          rcases h2 with rfl | h2
          · simp [live_zero]
          · have := hn a h2 (by omega); omega)
      (small_state w (t0 + W)) (by simp [length_slice_one]) (by simp [length_slice_one])
      (by omega) (Nat.le_refl _) (by omega)
    have hst : stale t0 (t0 + W) = 0 := by unfold stale; rw [if_neg (by omega)]
    rw [hst, length_slice_one] at hcost
    simp only [credit, Nat.zero_le, if_pos, Nat.sub_zero] at hcost
    simp only [state, step, Nat.add_mul] at *
    omega

/-- The first `d` levels behave like a binary counter. -/
def Counter (w : Workload) : Nat → Nat → Nat → Levels → Prop
  | 0, i, e, _ => 2 ^ i ∣ e
  | _ + 1, _, e, [] => e = 0
  | d + 1, i, e, none :: ls => Counter w d (i + 1) e ls
  | d + 1, i, e, some r :: ls => ∃ b, b + 2 ^ i = e ∧ r = slice w b (2 ^ i) ∧
      Counter w d (i + 1) b ls

theorem counter_dvd {w d i e ls} (h : Counter w d i e ls) : 2 ^ i ∣ e := by
  induction d generalizing i e ls with
  | zero => exact h
  | succ d ih =>
    have hd : 2 ^ i ∣ 2 ^ (i + 1) := ⟨2, Nat.pow_succ ..⟩
    match ls, h with
    | [], h => have h : e = 0 := h; subst h; exact Nat.dvd_zero _
    | none :: ls, h => exact Nat.dvd_trans hd (ih (i := i + 1) (ls := ls) h)
    | some r :: ls, ⟨b, hb, _, h⟩ =>
      rw [← hb]
      exact Nat.dvd_add (Nat.dvd_trans hd (ih h)) (Nat.dvd_refl _)

theorem push_charge {j d i e N ls} (h : Counter (pulse j) d i e ls) (hi : i + d = j)
    (hN : e + 2 ^ i = N) :
    Counter (pulse j) d i N (push ((plain (pulse j)).merge N) i ls (slice (pulse j) e (2 ^ i))).1 ∧
    charge j N ≤
      (push ((plain (pulse j)).merge N) i ls (slice (pulse j) e (2 ^ i))).2 + charge i N := by
  induction d generalizing i e ls with
  | zero =>
    have : i = j := by omega
    subst this
    exact ⟨hN ▸ Nat.dvd_add h (Nat.dvd_refl _), by omega⟩
  | succ d ih =>
    have hpos := Nat.two_pow_pos i
    have hp := two_pow_succ i
    match ls, h with
    | [], h =>
      have h : e = 0 := h
      subst h
      refine ⟨⟨0, hN, rfl, ?_⟩, ?_⟩
      · cases d with
        | zero => exact Nat.dvd_zero _
        | succ d => rfl
      · have : charge j N ≤ charge i N := charge_stop (by
          intro hd
          have := Nat.le_of_dvd (by omega) hd
          omega)
        omega
    | none :: ls, h =>
      have h : Counter (pulse j) d (i + 1) e ls := h
      refine ⟨⟨e, hN, rfl, h⟩, ?_⟩
      have : charge j N ≤ charge i N := charge_stop (by
        intro hd
        rw [← hN] at hd
        have := Nat.le_of_dvd hpos ((Nat.dvd_add_right (counter_dvd h)).1 hd)
        omega)
      omega
    | some r :: ls, ⟨b, hb, hr, h'⟩ =>
      subst hb hr
      have hdb := counter_dvd h'
      have hlen1 := length_pulse j (i + 1) b (by omega) hdb
      have hih := ih (e := b) h' (by omega) (by omega)
      have hdN : 2 ^ (i + 1) ∣ N := by
        rw [← hN, show b + 2 ^ i + 2 ^ i = b + 2 ^ (i + 1) by omega]
        exact Nat.dvd_add hdb (Nat.dvd_refl _)
      simp only [charge, if_pos hdN] at hih
      have hm : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by omega
      rw [hm] at hih hlen1
      subst hN
      simp only [push, merge_slice]
      rw [if_neg (by omega)]
      refine ⟨hih.1, ?_⟩
      have := hih.2
      simp only
      omega

/-- There is a workload where the collection never has more than `n = 2^j` keys, but over any window
we write at least `log2(n)` entries per operation, minus a constant. -/
theorem write_amp_tight (j t : Nat) :
    live (pulse j) t ≤ 2 ^ j ∧ t * (j + 1) ≤ (state (pulse j) t).written + 2 ^ (j + 1) := by
  refine ⟨live_pulse j t, ?_⟩
  suffices Counter (pulse j) j 0 t (state (pulse j) t).levels ∧
      charges j t ≤ (state (pulse j) t).written by
    have := charges_ge j t; omega
  induction t with
  | zero =>
    refine ⟨?_, by simp [charges]⟩
    cases j with
    | zero => exact Nat.dvd_zero _
    | succ j => rfl
  | succ t ih =>
    have := push_charge (N := t + 1) ih.1 (by omega) (by simp)
    rw [Nat.pow_zero] at this
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    simp only [charge] at h2
    simp only [state, step, charges]
    omega

/-! ### If nothing cancels, we behave the same as algorithm 1 -/

theorem same_push {w T N i e ls} (hw : Full w T) (h : RunCount.Inv w i e ls)
    (hN : e + 2 ^ i = N) (hT : N ≤ T) :
    push (w.merge N) i ls (slice w e (2 ^ i)) = RunCount.push (w.merge N) ls (slice w e (2 ^ i)) := by
  induction ls generalizing i e with
  | nil => rfl
  | cons l ls ih =>
    cases l with
    | none => rfl
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      have hp : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [two_pow_succ]; omega
      have hlen := hw (i + 1) b (RunCount.inv_dvd h) (by omega)
      have hih := ih h (by omega)
      have := Nat.two_pow_pos i
      rw [hp] at hlen hih
      subst hN
      simp only [push, RunCount.push, merge_slice]
      rw [if_neg (by omega), hih]

theorem same_state {w T t} (hw : Full w T) (ht : t ≤ T) :
    (state w t).levels = (RunCount.state w t).levels ∧
    (state w t).written = (RunCount.state w t).written := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have := same_push (N := t + 1) hw (RunCount.inv_state w t) (by simp) ht
    rw [Nat.pow_zero] at this
    simp only [state, step, RunCount.state, RunCount.step, h1, h2, this, and_self]

/-- After inserting `n = 2^j - 1` keys we have `log2(n+1)` runs. -/
theorem reads_tight (j : Nat) : reads (state insertOnly (2 ^ j - 1)) = j := by
  rw [reads, runs, (same_state (full_insertOnly _) (Nat.le_refl (2 ^ j - 1))).1]
  exact RunCount.reads_tight insertOnly j

/-- After inserting `n = 2^j - 1` keys, reading a key takes `log2(n+1)^2 / 2`. -/
theorem lookupCost_tight (j : Nat) :
    2 * lookupCost (runs (state insertOnly (2 ^ j - 1))) = j * (j + 1) := by
  rw [runs, (same_state (full_insertOnly _) (Nat.le_refl (2 ^ j - 1))).1]
  exact RunCount.lookupCost_insertOnly j

/-! ### If all new runs are small then they never reach the higher levels -/

/-- All the runs in `ls` are slices of `[t0, e)`. -/
def Fresh (w : Workload) (t0 : Nat) : Nat → Levels → Prop
  | _, [] => True
  | e, none :: ls => Fresh w t0 e ls
  | e, some r :: ls => ∃ a, t0 ≤ a ∧ a < e ∧ r = slice w a (e - a) ∧ Fresh w t0 a ls

theorem absorb_push {w t0 N i e lo rest c} (h : Fresh w t0 e lo) (ht : t0 ≤ e) (he : e < N)
    (hc : c = slice w e (N - e)) (hne : 0 < lo.length)
    (hs : ∀ a, t0 ≤ a → a < N → (slice w a (N - a)).length ≤ 2 ^ (i + lo.length - 1)) :
    ∃ lo', (push (w.merge N) i (lo ++ rest) c).1 = lo' ++ rest ∧ lo'.length = lo.length ∧
      Fresh w t0 N lo' := by
  induction lo generalizing i e c with
  | nil => simp at hne
  | cons l lo ih =>
    cases l with
    | none => exact ⟨some c :: lo, rfl, rfl, e, ht, he, hc, h⟩
    | some r =>
      obtain ⟨a, h1, h2, rfl, h3⟩ := h
      have hm : w.merge N (slice w a (e - a)) c = slice w a (N - a) := by
        rw [hc]; exact merge_slice_to w (by omega) (by omega)
      simp only [List.cons_append, push, hm]
      split
      · exact ⟨some (slice w a (N - a)) :: lo, rfl, rfl, a, h1, by omega, rfl, h3⟩
      · rename_i hfit
        have hsa := hs a h1 (by omega)
        have hpos : 0 < lo.length := by
          cases lo with
          | nil => simp at hsa; omega
          | cons => simp
        obtain ⟨lo', g1, g2, g3⟩ := ih (i := i + 1) h3 h1 (by omega) rfl hpos (by
          rwa [show i + 1 + lo.length - 1 = i + (some (slice w a (e - a)) :: lo).length - 1 by
            simp only [List.length_cons]; omega])
        exact ⟨none :: lo', by rw [g1]; rfl, by simp [g2], g3⟩

/-- If the first `p+1` levels are empty at time `t0`, and all slices after time `t0` have at most
`2^p` rows, then nothing past the first `p+1` levels ever gets merged again. -/
theorem absorb (w : Workload) (t0 p : Nat) (rest : Levels)
    (h0 : (state w t0).levels = List.replicate (p + 1) none ++ rest)
    (hs : ∀ a t, t0 ≤ a → a < t → (slice w a (t - a)).length ≤ 2 ^ p) (d : Nat) :
    ∃ lo, (state w (t0 + d)).levels = lo ++ rest ∧ lo.length = p + 1 ∧ Fresh w t0 (t0 + d) lo := by
  induction d with
  | zero =>
    refine ⟨_, h0, by simp, ?_⟩
    generalize p + 1 = n
    induction n with
    | zero => trivial
    | succ n ih => exact ih
  | succ d ih =>
    obtain ⟨lo, h1, h2, h3⟩ := ih
    obtain ⟨lo', g1, g2, g3⟩ := absorb_push (N := t0 + d + 1) (i := 0) (rest := rest)
      (c := slice w (t0 + d) 1) h3 (by omega) (by omega)
      (by rw [show t0 + d + 1 - (t0 + d) = 1 by omega]) (by omega)
      (by intro a ha1 ha2; rw [h2, show 0 + (p + 1) - 1 = p by omega]; exact hs a _ ha1 ha2)
    refine ⟨lo', ?_, by omega, g3⟩
    rw [← Nat.add_assoc]
    simp only [state, step, h1]
    exact g1

/-! ### Space is not O(n), and lag is unbounded -/

/-- The first level after an even number of steps of the loop. -/
def Even (l : Option Run) : Prop := l = none ∨ l = some []

theorem even_push {x l} (rest : Levels) (h : Even l) :
    (push merge 0 (l :: rest) (Op.run ⟨x, true⟩)).1 = some [(x, 1)] :: rest := by
  rcases h with rfl | rfl <;> simp [push, merge, Op.run, Op.count]

theorem odd_push {x} (rest : Levels) :
    (push merge 0 (some [(x, 1)] :: rest) (Op.run ⟨x, false⟩)).1 = some [] :: rest := by
  simp [push, merge, Op.run, Op.count]

/-- The loop never touches anything past the first level. -/
theorem stuck_levels (j : Nat) (hj : 2 ≤ j) :
    ∃ rest : Levels, Present (rest.filterMap id) 0 ∧
      space (rest.filterMap id) = 2 ^ (j + 1) - 2 ∧ ∀ m,
      (∃ l, (state (stuck j) (2 ^ (j + 1) - 2 + 2 * m)).levels = l :: rest ∧ Even l) ∧
      (state (stuck j) (2 ^ (j + 1) - 2 + 2 * m + 1)).levels = some [(2 ^ j, 1)] :: rest := by
  obtain ⟨rest, h1, h2, h3⟩ := RunCount.stuck_setup j hj
  rw [← (same_state (full_stuck j) (Nat.le_refl _)).1] at h1
  refine ⟨rest, h2, h3, ?_⟩
  have odd : ∀ m,
      (∃ l, (state (stuck j) (2 ^ (j + 1) - 2 + 2 * m)).levels = l :: rest ∧ Even l) →
      (state (stuck j) (2 ^ (j + 1) - 2 + 2 * m + 1)).levels = some [(2 ^ j, 1)] :: rest := by
    rintro m ⟨l, hl, he⟩
    have hop := stuck_loop j hj m false
    simp only [Bool.toNat_false, Nat.add_zero] at hop
    simp only [state, step, hl, slice_one, hop, merge_plain]
    exact even_push rest he
  intro m
  induction m with
  | zero =>
    have : ∃ l, (state (stuck j) (2 ^ (j + 1) - 2 + 2 * 0)).levels = l :: rest ∧ Even l :=
      ⟨none, h1, .inl rfl⟩
    exact ⟨this, odd 0 this⟩
  | succ m ih =>
    have hop := stuck_loop j hj m true
    simp only [Bool.toNat_true] at hop
    have : ∃ l, (state (stuck j) (2 ^ (j + 1) - 2 + 2 * (m + 1))).levels = l :: rest ∧ Even l := by
      refine ⟨some [], ?_, .inr rfl⟩
      rw [show 2 ^ (j + 1) - 2 + 2 * (m + 1) = 2 ^ (j + 1) - 2 + 2 * m + 1 + 1 by omega]
      show (step _ (state (stuck j) (2 ^ (j + 1) - 2 + 2 * m + 1)) _).levels = _
      rw [slice_one, hop, merge_plain]
      simp only [step, ih.2]
      exact odd_push rest
    exact ⟨this, odd _ this⟩

/-- There is a workload where the collection peaks at `M = 2^j` keys and is then reduced to at most
3 keys, but forever after we store `2M - 2` entries, including entries for a deleted key. -/
theorem stuck_forever (j t : Nat) (hj : 2 ≤ j) (ht : 2 ^ (j + 1) - 2 ≤ t) :
    live (stuck j) (2 ^ j) = 2 ^ j ∧
    (∀ s, live (stuck j) s ≤ 2 ^ j) ∧
    live (stuck j) t ≤ 3 ∧
    get (slice (stuck j) 0 t) 0 = 0 ∧
    Present (runs (state (stuck j) t)) 0 ∧
    2 ^ (j + 1) - 2 ≤ space (runs (state (stuck j) t)) := by
  obtain ⟨l1, l2, l3, l4⟩ := live_stuck j t hj ht
  refine ⟨l1, l2, l3, l4, ?_⟩
  obtain ⟨rest, ⟨r, hr, hk⟩, r2, r3⟩ := stuck_levels j hj
  have : ∃ l, (state (stuck j) t).levels = l :: rest := by
    obtain ⟨m, rfl | rfl⟩ : ∃ m, t = 2 ^ (j + 1) - 2 + 2 * m ∨ t = 2 ^ (j + 1) - 2 + 2 * m + 1 :=
      ⟨(t - (2 ^ (j + 1) - 2)) / 2, by omega⟩
    · obtain ⟨l, h, -⟩ := (r3 m).1; exact ⟨l, h⟩
    · exact ⟨_, (r3 m).2⟩
  obtain ⟨l, hl⟩ := this
  rw [runs, hl]
  constructor
  · refine ⟨r, ?_, hk⟩
    cases l <;> simp only [List.filterMap_cons, id, List.mem_cons, hr, or_true]
  · cases l <;> simp only [List.filterMap_cons, id, space] <;> omega

end Lsm.KeepSmall

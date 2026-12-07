import Lsm.Basic

/-!
Algorithm 1: whenever a level has two runs, merge them and put the result on the next level.
-/

namespace Lsm.RunCount

/-- Newest level first. -/
abbrev Levels := List (Option Run)

/-- Add a run to the first level. Returns the new levels and the number of entries written. -/
def push (mg : Run → Run → Run) : Levels → Run → Levels × Nat
  | [], c => ([some c], 0)
  | none :: ls, c => (some c :: ls, 0)
  | some r :: ls, c =>
    let m := mg r c
    let (ls', cost) := push mg ls m
    (none :: ls', m.length + cost)

structure State where
  levels : Levels := []
  /-- Total entries written so far. -/
  written : Nat := 0

def step (mg : Run → Run → Run) (s : State) (c : Run) : State :=
  let (levels, cost) := push mg s.levels c
  { levels, written := s.written + 1 + cost }

/-- The state after `t` operations. -/
def state (w : Workload) : Nat → State
  | 0 => {}
  | t + 1 => step (w.merge (t + 1)) (state w t) (slice w t 1)

def runs (s : State) : List Run := s.levels.filterMap id

/-! ### Every run is a slice -/

/-- `ls` are the levels from `i` onwards, and they cover operations `[0, e)`. -/
def Inv (w : Workload) : Nat → Nat → Levels → Prop
  | _, e, [] => e = 0
  | i, e, none :: ls => Inv w (i + 1) e ls
  | i, e, some r :: ls => ∃ b, b + 2 ^ i = e ∧ r = slice w b (2 ^ i) ∧ Inv w (i + 1) b ls

theorem inv_push {w i e ls} (h : Inv w i e ls) :
    Inv w i (e + 2 ^ i) (push (w.merge (e + 2 ^ i)) ls (slice w e (2 ^ i))).1 := by
  induction ls generalizing i e with
  | nil => simp only [Inv] at h; subst h; exact ⟨0, rfl, rfl, rfl⟩
  | cons l ls ih =>
    cases l with
    | none => exact ⟨e, rfl, rfl, h⟩
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      have := ih h
      simp only [push, merge_slice, Inv]
      rw [two_pow_succ, Nat.two_mul] at this
      rw [Nat.add_assoc]; exact this

theorem inv_state (w : Workload) (t : Nat) : Inv w 0 t (state w t).levels := by
  induction t with
  | zero => rfl
  | succ t ih => have := inv_push ih; rwa [Nat.pow_zero] at this

theorem inv_dvd {w i e ls} (h : Inv w i e ls) : 2 ^ i ∣ e := by
  induction ls generalizing i e with
  | nil => simp only [Inv] at h; subst h; exact Nat.dvd_zero _
  | cons l ls ih =>
    have hd : 2 ^ i ∣ 2 ^ (i + 1) := ⟨2, Nat.pow_succ ..⟩
    cases l with
    | none => exact Nat.dvd_trans hd (ih h)
    | some r =>
      obtain ⟨b, rfl, -, h⟩ := h
      exact Nat.dvd_add (Nat.dvd_trans hd (ih h)) (Nat.dvd_refl _)

/-- Reads return the right answer. -/
theorem correct (w : Ops) (t k : Nat) :
    lookup (runs (state w t)) k = get (slice w 0 t) k := by
  suffices ∀ ls i e, Inv w i e ls → lookup (ls.filterMap id) k = get (slice w 0 e) k from
    this _ _ _ (inv_state w t)
  intro ls
  induction ls with
  | nil => intro i e h; simp only [Inv] at h; subst h; rfl
  | cons l ls ih =>
    intro i e h
    cases l with
    | none => exact ih _ _ h
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      have := ih _ _ h
      simp only [List.filterMap_cons, id, lookup, this]
      rw [get_slice_add, Nat.zero_add]; omega

/-! ### Read: log2(N+1) runs -/

def reads (s : State) : Nat := (runs s).length

theorem reads_aux {w i e ls} (h : Inv w i e ls) :
    2 ^ i * 2 ^ (ls.filterMap id).length ≤ e + 2 ^ i := by
  induction ls generalizing i e with
  | nil => simp
  | cons l ls ih =>
    have p1 := two_pow_succ i
    cases l with
    | none =>
      have := ih h
      rw [p1, Nat.mul_assoc] at this
      have hp : 2 ^ i * 1 ≤ 2 ^ i * 2 ^ (ls.filterMap id).length :=
        Nat.mul_le_mul_left _ (Nat.two_pow_pos _)
      simp only [List.filterMap_cons, id]; omega
    | some r =>
      obtain ⟨b, rfl, -, h⟩ := h
      have := ih h
      rw [p1, Nat.mul_assoc] at this
      simp only [List.filterMap_cons, id, List.length_cons]
      rw [two_pow_succ, Nat.mul_left_comm]; omega

/-- `reads <= log2(N+1)` -/
theorem reads_le (w : Workload) (t : Nat) : 2 ^ reads (state w t) ≤ t + 1 := by
  simpa using reads_aux (inv_state w t)

theorem odd_not_dvd {i q : Nat} (h : 2 ^ (i + 1) ∣ 2 ^ i * q) : 2 ∣ q := by
  rw [Nat.pow_succ] at h
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos i) h

theorem reads_tight_aux {w ls} (j : Nat) {i e : Nat} (h : Inv w i e ls)
    (he : e + 2 ^ i = 2 ^ i * 2 ^ j) : (ls.filterMap id).length = j := by
  induction ls generalizing i e j with
  | nil =>
    simp only [Inv] at h; subst h
    cases j with
    | zero => rfl
    | succ j =>
      have : 2 ^ i * 1 ≤ 2 ^ i * 2 ^ j := Nat.mul_le_mul_left _ (Nat.two_pow_pos _)
      have := Nat.two_pow_pos i
      rw [two_pow_succ, Nat.mul_left_comm] at he; omega
  | cons l ls ih =>
    have hi := Nat.two_pow_pos i
    cases j with
    | zero =>
      have he : e = 0 := by simp at he; omega
      subst he
      cases l with
      | none => exact ih 0 (e := 0) h (by simp)
      | some r => obtain ⟨b, hb, -⟩ := h; omega
    | succ j =>
      have hj : 2 ^ i * 2 ^ (j + 1) = 2 * (2 ^ i * 2 ^ j) := by
        rw [two_pow_succ, Nat.mul_left_comm]
      cases l with
      | none =>
        exfalso
        have h : Inv w (i + 1) e ls := h
        have hd := inv_dvd h
        have hd2 : 2 ^ (i + 1) ∣ 2 ^ i * 2 ^ (j + 1) :=
          ⟨2 ^ j, by rw [two_pow_succ, two_pow_succ, Nat.mul_left_comm, Nat.mul_assoc]⟩
        rw [← he] at hd2
        have := (Nat.dvd_add_right hd).1 hd2
        have := Nat.le_of_dvd hi this
        rw [two_pow_succ] at this; omega
      | some r =>
        obtain ⟨b, rfl, -, h⟩ := h
        have := ih j h (by rw [two_pow_succ, Nat.mul_assoc]; omega)
        simp [this]

/-- For every workload, however small the collection, `reads = log2(N+1)` infinitely often. -/
theorem reads_tight (w : Workload) (j : Nat) : reads (state w (2 ^ j - 1)) = j := by
  apply reads_tight_aux j (inv_state w (2 ^ j - 1))
  have := Nat.two_pow_pos j
  simp; omega

/-! ### Write: O(log(n)) entries per operation -/

/-- How much a run at level `i` has saved up to pay for future merges. -/
def credit (L i : Nat) : Nat := if i ≤ L then (L - i + 1) * 2 ^ i else 2 ^ L

theorem credit_succ (L i : Nat) : min (2 ^ (i + 1)) (2 ^ L) + credit L (i + 1) ≤ 2 * credit L i := by
  unfold credit
  by_cases h : i + 1 ≤ L
  · rw [if_pos h, if_pos (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, L = i + 1 + d := ⟨L - (i + 1), by omega⟩
    have e1 : i + 1 + d - (i + 1) + 1 = d + 1 := by omega
    have e2 : i + 1 + d - i + 1 = d + 2 := by omega
    rw [e1, e2, two_pow_succ]
    simp only [Nat.add_mul, Nat.mul_left_comm d 2]
    omega
  · rw [if_neg h]
    by_cases h' : i ≤ L
    · rw [if_pos h']
      have : i = L := by omega
      subst this; simp; omega
    · rw [if_neg h']; omega

def potential (L : Nat) : Nat → Levels → Nat
  | _, [] => 0
  | i, none :: ls => potential L (i + 1) ls
  | i, some _ :: ls => credit L i + potential L (i + 1) ls

theorem push_cost {w M L i e ls} (h : Inv w i e ls) (hL : 2 * M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ e + 2 ^ i → s = 0 ∨ e + 2 ^ i ≤ 2 * s → live w s ≤ M) :
    let p := push (w.merge (e + 2 ^ i)) ls (slice w e (2 ^ i))
    p.2 + potential L i p.1 ≤ potential L i ls + credit L i := by
  induction ls generalizing i e with
  | nil => simp [push, potential]
  | cons l ls ih =>
    cases l with
    | none => simp [push, potential]; omega
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      have hp := two_pow_succ i
      have hN : b + 2 ^ (i + 1) = b + 2 ^ i + 2 ^ i := by omega
      have hih := ih h (by rw [hN]; exact hM)
      have hlen := length_slice w b (2 ^ i + 2 ^ i)
      have hlen2 := length_slice_live w b (2 ^ i + 2 ^ i)
      have hb : b = 0 ∨ 2 ^ (i + 1) ≤ b := by
        rcases Nat.eq_zero_or_pos b with hb | hb
        · exact .inl hb
        · exact .inr (Nat.le_of_dvd hb (inv_dvd h))
      have := hM b (by omega) (by omega)
      have := hM (b + (2 ^ i + 2 ^ i)) (by omega) (by omega)
      have := credit_succ L i
      have hm : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by omega
      rw [hm, ← Nat.add_assoc] at hih
      simp only [push, potential, merge_slice] at hih ⊢
      omega

/-- If the collection never had more than `M` keys then we write `log2(2M) + O(1)` entries
per operation. -/
theorem written_le (w : Workload) (t M L : Nat) (hL : 2 * M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ t → live w s ≤ M) : (state w t).written ≤ t * (L + 2) := by
  suffices (state w t).written + potential L 0 (state w t).levels ≤ t * (L + 2) by omega
  induction t with
  | zero => simp [state, potential]
  | succ t ih =>
    have := ih (fun s hs => hM s (by omega))
    have hc := push_cost (inv_state w t) hL (fun s hs _ => hM s hs)
    rw [Nat.pow_zero] at hc
    have : credit L 0 = L + 1 := by simp [credit]
    simp only [state, step, Nat.add_mul] at *
    omega

theorem written_mono (w : Workload) (t d : Nat) :
    (state w t).written ≤ (state w (t + d)).written := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => rw [← Nat.add_assoc]; simp only [state, step]; omega

/-- Over a window of `W` operations starting at time `t0`, during which the collection never has
more than `n` keys, we write `log2(2n) + O(1)` entries per operation, plus a constant that doesn't
depend on `W`. -/
theorem write_amp_le (w : Workload) (t0 n L : Nat) (hL : 2 * n ≤ 2 ^ L) :
    ∃ C, ∀ W, (∀ s, t0 ≤ s → s ≤ t0 + W → live w s ≤ n) →
      (state w (t0 + W)).written ≤ (state w t0).written + W * (L + 2) + C := by
  -- by time 2*t0, every run that will be merged again starts at time 0 or after t0
  refine ⟨(state w (2 * t0)).written + potential L 0 (state w (2 * t0)).levels, ?_⟩
  intro W hn
  by_cases hW : W ≤ t0
  · have := written_mono w (t0 + W) (t0 - W)
    rw [show t0 + W + (t0 - W) = 2 * t0 by omega] at this
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, W = t0 + d := ⟨W - t0, by omega⟩
    rw [show t0 + (t0 + d) = 2 * t0 + d by omega] at *
    suffices (state w (2 * t0 + d)).written + potential L 0 (state w (2 * t0 + d)).levels ≤
        (state w (2 * t0)).written + potential L 0 (state w (2 * t0)).levels + d * (L + 2) by
      rw [Nat.add_mul]; omega
    clear hW
    induction d with
    | zero => simp
    | succ d ih =>
      have ih := ih (fun s h1 h2 => hn s h1 (by omega))
      have hc := push_cost (M := n) (inv_state w (2 * t0 + d)) hL (by
        intro s hs hs'
        rw [Nat.pow_zero] at *
        rcases hs' with rfl | hs'
        · simp [live_zero]
        · exact hn s (by omega) (by omega))
      rw [Nat.pow_zero] at hc
      have : credit L 0 = L + 1 := by simp [credit]
      rw [← Nat.add_assoc]
      simp only [state, step, Nat.add_mul] at *
      omega

theorem push_charge {j i e ls} (h : Inv (pulse j) i e ls) (hi : i ≤ j) :
    charge j (e + 2 ^ i) ≤
      (push ((plain (pulse j)).merge (e + 2 ^ i)) ls (slice (pulse j) e (2 ^ i))).2 + charge i (e + 2 ^ i) := by
  induction ls generalizing i e with
  | nil =>
    have h : e = 0 := h
    subst h
    have : charge j (0 + 2 ^ i) ≤ charge i (0 + 2 ^ i) := charge_stop (by
      intro hd
      have := Nat.le_of_dvd (by have := Nat.two_pow_pos i; omega) hd
      have := Nat.two_pow_pos i
      have := two_pow_succ i
      omega)
    omega
  | cons l ls ih =>
    have hpos := Nat.two_pow_pos i
    have hp := two_pow_succ i
    cases l with
    | none =>
      have h : Inv (pulse j) (i + 1) e ls := h
      have : charge j (e + 2 ^ i) ≤ charge i (e + 2 ^ i) := charge_stop (by
        intro hd
        have := Nat.le_of_dvd hpos ((Nat.dvd_add_right (inv_dvd h)).1 hd)
        omega)
      omega
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      by_cases hij : i = j
      · subst hij; omega
      · have hih := ih h (by omega)
        have hlen := length_pulse j (i + 1) b (by omega) (inv_dvd h)
        have hd : 2 ^ (i + 1) ∣ b + 2 ^ (i + 1) := Nat.dvd_add (inv_dvd h) (Nat.dvd_refl _)
        simp only [charge, if_pos hd] at hih
        have hm : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by omega
        rw [hm] at hih hlen
        rw [← Nat.add_assoc] at hih
        simp only [push, merge_slice]
        rw [hlen]
        omega

/-- There is a workload where the collection never has more than `n = 2^j` keys, but over any window
we write at least `log2(n)` entries per operation, minus a constant. -/
theorem write_amp_tight (j t : Nat) :
    live (pulse j) t ≤ 2 ^ j ∧ t * (j + 1) ≤ (state (pulse j) t).written + 2 ^ (j + 1) := by
  refine ⟨live_pulse j t, ?_⟩
  suffices charges j t ≤ (state (pulse j) t).written by have := charges_ge j t; omega
  induction t with
  | zero => simp [charges]
  | succ t ih =>
    have := push_charge (inv_state (pulse j) t) (Nat.zero_le j)
    rw [Nat.pow_zero] at this
    simp only [charge] at this
    simp only [state, step, charges]
    omega

/-- Entries weighted by level. -/
def weight : Nat → Levels → Nat
  | _, [] => 0
  | i, none :: ls => weight (i + 1) ls
  | i, some _ :: ls => i * 2 ^ i + weight (i + 1) ls

theorem push_weight {i e ls} (h : Inv insertOnly i e ls) :
    let p := push ((plain insertOnly).merge (e + 2 ^ i)) ls (slice insertOnly e (2 ^ i))
    weight i p.1 = weight i ls + i * 2 ^ i + p.2 := by
  induction ls generalizing i e with
  | nil => simp [push, weight]
  | cons l ls ih =>
    cases l with
    | none => simp [push, weight]; omega
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      have := ih h
      have hm : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by have := two_pow_succ i; omega
      rw [hm, ← Nat.add_assoc] at this
      simp only [push, weight, merge_slice, length_insertOnly, Nat.add_mul, Nat.mul_add] at *
      omega

theorem written_insertOnly (t : Nat) :
    (state insertOnly t).written = t + weight 0 (state insertOnly t).levels := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have := push_weight (inv_state insertOnly t)
    rw [Nat.pow_zero] at this
    simp only [state, step] at *
    omega

theorem weight_pow {w ls i} (j : Nat) (h : Inv w i (2 ^ (i + j)) ls) :
    (i + j) * 2 ^ (i + j) ≤ weight i ls := by
  induction ls generalizing i j with
  | nil => simp only [Inv] at h; have := Nat.two_pow_pos (i + j); omega
  | cons l ls ih =>
    cases l with
    | none =>
      cases j with
      | zero =>
        have h : Inv w (i + 1) (2 ^ i) ls := h
        have h1 := Nat.le_of_dvd (Nat.two_pow_pos _) (inv_dvd h)
        have := Nat.two_pow_pos i
        rw [two_pow_succ] at h1; omega
      | succ j =>
        have e : i + (j + 1) = i + 1 + j := by omega
        rw [e] at h ⊢
        have h : Inv w (i + 1) (2 ^ (i + 1 + j)) ls := h
        exact ih j h
    | some r =>
      obtain ⟨b, hb, -, h⟩ := h
      cases j with
      | zero => simp [weight]
      | succ j =>
        exfalso
        have hd := inv_dvd h
        have hd2 : 2 ^ (i + 1) ∣ 2 ^ (i + (j + 1)) := Nat.pow_dvd_pow 2 (by omega)
        rw [← hb] at hd2
        have h1 := Nat.le_of_dvd (Nat.two_pow_pos _) ((Nat.dvd_add_right hd).1 hd2)
        have := Nat.two_pow_pos i
        rw [two_pow_succ] at h1; omega

/-- After inserting `n = 2^j` keys we have written at least `log2(n)` entries per operation. -/
theorem written_tight (j : Nat) : 2 ^ j * j ≤ (state insertOnly (2 ^ j)).written := by
  have := weight_pow (w := insertOnly) (i := 0) j (by simpa using inv_state insertOnly (2 ^ j))
  rw [written_insertOnly, Nat.mul_comm]
  have := Nat.two_pow_pos j
  simp at *; omega

/-! ### Space: O(n * log(N/n)) entries -/

theorem space_deep {w M L i e ls} (h : Inv w i e ls) (hL : 2 * M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ e → live w s ≤ M) :
    space (ls.filterMap id) ≤ 2 ^ L * (ls.filterMap id).length := by
  induction ls generalizing i e with
  | nil => simp [space]
  | cons l ls ih =>
    cases l with
    | none => exact ih h hM
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      have := Nat.two_pow_pos i
      have := ih h (fun s hs => hM s (by omega))
      have := length_slice_live w b (2 ^ i)
      have := hM b (by omega)
      have := hM (b + 2 ^ i) (by omega)
      simp only [List.filterMap_cons, id, List.length_cons, space, Nat.mul_add]
      omega

theorem space_aux {w M L i e ls} (h : Inv w i e ls) (hi : i ≤ L) (hL : 2 * M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ e → live w s ≤ M) :
    ∃ c, 2 ^ L * 2 ^ c ≤ e + 2 ^ L ∧ space (ls.filterMap id) + 2 ^ i ≤ 2 ^ L + 2 ^ L * c := by
  by_cases hiL : i = L
  · subst hiL
    refine ⟨_, reads_aux h, ?_⟩
    have := space_deep h hL hM
    omega
  · have hp := two_pow_succ i
    induction ls generalizing i e with
    | nil =>
      have : 2 ^ i ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hi
      exact ⟨0, by simp, by simp [space]; omega⟩
    | cons l ls ih =>
      have next : ∀ e', Inv w (i + 1) e' ls → e' ≤ e → ∃ c, 2 ^ L * 2 ^ c ≤ e' + 2 ^ L ∧
          space (ls.filterMap id) + 2 ^ (i + 1) ≤ 2 ^ L + 2 ^ L * c := by
        intro e' h' he
        by_cases hiL' : i + 1 = L
        · subst hiL'
          refine ⟨_, reads_aux h', ?_⟩
          have := space_deep h' hL (fun s hs => hM s (by omega))
          omega
        · exact ih h' (by omega) (fun s hs => hM s (by omega)) hiL' (two_pow_succ _)
      cases l with
      | none =>
        obtain ⟨c, h1, h2⟩ := next e h (Nat.le_refl _)
        refine ⟨c, h1, ?_⟩
        simp only [List.filterMap_cons, id]; omega
      | some r =>
        obtain ⟨b, rfl, rfl, h⟩ := h
        obtain ⟨c, h1, h2⟩ := next b h (by omega)
        refine ⟨c, by omega, ?_⟩
        have := length_slice w b (2 ^ i)
        simp only [List.filterMap_cons, id, space]; omega

/-- If the collection never had more than `M` keys then, rounding `2M` up to `2^L`,
we store at most `2^L * (1 + log2(N/2^L + 1))` entries. -/
theorem space_le (w : Workload) (t M L : Nat) (hL : 2 * M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ t → live w s ≤ M) :
    ∃ c, 2 ^ L * 2 ^ c ≤ t + 2 ^ L ∧ space (runs (state w t)) ≤ 2 ^ L * (1 + c) := by
  obtain ⟨c, h1, h2⟩ := space_aux (inv_state w t) (Nat.zero_le L) hL hM
  refine ⟨c, h1, ?_⟩
  simp only [runs, Nat.mul_add]; omega

/-- Insert `n` keys, then alternate between inserting a new key and deleting the oldest key. -/
def sliding (n : Nat) : Ops := fun t =>
  if t < n then ⟨t, true⟩
  else if (t - n) % 2 = 0 then ⟨n + (t - n) / 2, true⟩
  else ⟨(t - n) / 2, false⟩

/-- At time `t`, `sliding n` contains keys `[lo n t, hi n t)`. -/
def lo (n t : Nat) : Nat := (t - n) / 2
def hi (n t : Nat) : Nat := if t < n then t else n + (t - n + 1) / 2

theorem get_sliding (n t k : Nat) (hn : 0 < n) :
    get (slice (sliding n) 0 t) k = if lo n t ≤ k ∧ k < hi n t then 1 else 0 := by
  induction t with
  | zero => simp [slice_zero, get, hi, hn]
  | succ t ih =>
    simp only [slice_succ, slice_zero, get_merge, ih, Nat.zero_add, sliding, lo, hi]
    by_cases h1 : t < n
    · simp only [if_pos h1, Op.run, get, Op.count]
      grind
    · simp only [if_neg h1, Op.run, get, Op.count]
      by_cases h2 : (t - n) % 2 = 0
      · simp only [if_pos h2]; grind
      · simp only [if_neg h2]; grind

theorem live_sliding (n t : Nat) (hn : 0 < n) : live (sliding n) t ≤ n + 1 := by
  apply length_le (wf_slice ..) (lo n t) (n + 1)
  intro k hk
  rw [get_sliding n t k hn] at hk
  have : lo n t ≤ k ∧ k < hi n t := by
    apply Decidable.byContradiction; intro hc; exact hk (if_neg hc)
  refine ⟨this.1, ?_⟩
  have := this.2
  unfold lo hi at *
  split at this <;> omega

theorem length_sliding (n b l : Nat) (hn : 0 < n) (hl : 2 * n ≤ l) :
    n ≤ (slice (sliding n) b l).length := by
  apply length_ge (wf_slice ..) (hi n (b + l) - n) n
  intro k h1 h2
  have e := get_slice_add (sliding n) 0 b l k
  rw [Nat.zero_add, get_sliding n b k hn, get_sliding n (b + l) k hn] at e
  have hh : hi n (b + l) = n + (b + l - n + 1) / 2 := by unfold hi; rw [if_neg (by omega)]
  have hb : hi n b ≤ hi n (b + l) - n := by rw [hh]; unfold hi; split <;> omega
  have a1 : lo n (b + l) ≤ k ∧ k < hi n (b + l) := by unfold lo; omega
  have a2 : ¬ (lo n b ≤ k ∧ k < hi n b) := by omega
  rw [if_pos a1, if_neg a2] at e
  omega

theorem space_tight_aux {n L i e ls} (hn : 0 < n) (hL : 2 * n ≤ 2 ^ L)
    (h : Inv (sliding n) i e ls) :
    n * (ls.filterMap id).length ≤ space (ls.filterMap id) + n * (L - i) := by
  induction ls generalizing i e with
  | nil => simp
  | cons l ls ih =>
    cases l with
    | none =>
      have := ih h
      have : n * (L - (i + 1)) ≤ n * (L - i) := Nat.mul_le_mul_left _ (by omega)
      simp only [List.filterMap_cons, id]; omega
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      have := ih h
      simp only [List.filterMap_cons, id, List.length_cons, space, Nat.mul_add]
      by_cases hi : i < L
      · have e : L - i = (L - (i + 1)) + 1 := by omega
        rw [e, Nat.mul_add]; omega
      · have e : L - i = L - (i + 1) := by omega
        have : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have := length_sliding n b (2 ^ i) hn (by omega)
        rw [e]; omega

/-- There is a workload where the collection never has more than `n+1` keys but, rounding `2n` up
to `2^L`, we store at least `n * (log2(N+1) - L)` entries. -/
theorem space_tight (n L j : Nat) (hn : 0 < n) (hL : 2 * n ≤ 2 ^ L) :
    (∀ t, live (sliding n) t ≤ n + 1) ∧
    n * j ≤ space (runs (state (sliding n) (2 ^ j - 1))) + n * L := by
  refine ⟨fun t => live_sliding n t hn, ?_⟩
  have h1 := space_tight_aux hn hL (inv_state (sliding n) (2 ^ j - 1))
  have h2 := reads_tight (sliding n) j
  simp only [reads, runs] at *
  rw [h2] at h1; simpa using h1

/-! ### Space when the collection has shrunk: O(n_max * log(N/n_max)) entries -/

/-- Forget about all the levels before level `m`. -/
theorem drop_low {w m i e ls} (h : Inv w i e ls) (hi : i ≤ m) :
    ∃ e' ls', Inv w m e' ls' ∧ e' ≤ e ∧ e + 2 ^ i ≤ e' + 2 ^ m ∧
      space (ls'.filterMap id) ≤ space (ls.filterMap id) := by
  by_cases him : i = m
  · subst him; exact ⟨e, ls, h, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · induction ls generalizing i e with
    | nil =>
      have h : e = 0 := h
      subst h
      exact ⟨0, [], rfl, Nat.le_refl _, by
        have : 2 ^ i ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hi
        omega, Nat.le_refl _⟩
    | cons l ls ih =>
      have hp := two_pow_succ i
      have next : ∀ e', Inv w (i + 1) e' ls → ∃ e'' ls', Inv w m e'' ls' ∧ e'' ≤ e' ∧
          e' + 2 ^ (i + 1) ≤ e'' + 2 ^ m ∧
          space (ls'.filterMap id) ≤ space (ls.filterMap id) := by
        intro e' h'
        by_cases him' : i + 1 = m
        · subst him'; exact ⟨e', ls, h', Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
        · exact ih h' (by omega) him'
      cases l with
      | none =>
        obtain ⟨e'', ls', h1, h2, h3, h4⟩ := next e h
        exact ⟨e'', ls', h1, h2, by omega, h4⟩
      | some r =>
        obtain ⟨b, rfl, rfl, h⟩ := h
        obtain ⟨e'', ls', h1, h2, h3, h4⟩ := next b h
        exact ⟨e'', ls', h1, by omega, by omega, by simp only [List.filterMap_cons, id, space]; omega⟩

/-- `sliding n` until time `T`, and then delete the `n` oldest keys. -/
def dump (n T : Nat) : Ops := fun t =>
  if t < T then sliding n t else ⟨lo n T + (t - T), false⟩

theorem dump_prefix (n T a l : Nat) (h : a + l ≤ T) :
    slice (dump n T) a l = slice (sliding n) a l :=
  slice_congr fun s _ _ => by simp only [dump]; rw [if_pos (by omega)]

/-- There is a workload where the collection never has more than `n+1` keys and currently has at
most one, but we store `n * log2(N/n)` entries, up to constant factors. -/
theorem space_amp_tight (n m j : Nat) (hn : 0 < n) (hm : 2 * n ≤ 2 ^ m) (hj : m < j) :
    (∀ s, s ≤ 2 ^ j - 2 ^ m + n → live (dump n (2 ^ j - 2 ^ m)) s ≤ n + 1) ∧
    live (dump n (2 ^ j - 2 ^ m)) (2 ^ j - 2 ^ m + n) ≤ 1 ∧
    n * (j - m) ≤ space (runs (state (dump n (2 ^ j - 2 ^ m)) (2 ^ j - 2 ^ m + n))) := by
  have hmj : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  rw [two_pow_succ] at hmj
  have hpow : 2 ^ j = 2 ^ m * 2 ^ (j - m) := by
    rw [← Nat.pow_add]; congr 1; omega
  generalize hT : 2 ^ j - 2 ^ m = T at *
  have hget : ∀ d k, d ≤ n → get (slice (dump n T) 0 (T + d)) k ≠ 0 →
      lo n T ≤ k ∧ k < hi n T ∧ ¬ (lo n T ≤ k ∧ k < lo n T + d) ∨
      (hi n T ≤ k ∧ k < lo n T + d) := by
    intro d k hd hk
    rw [get_slice_add, dump_prefix n T 0 T (by omega), get_sliding n T k hn, Nat.zero_add,
      get_slice_consecutive _ T d (lo n T) false (by
        intro i hi; simp only [dump]; rw [if_neg (by omega), Nat.add_sub_cancel_left])] at hk
    simp only [Op.count] at hk
    grind
  have hhi : hi n T ≤ lo n T + n + 1 := by unfold lo hi; split <;> omega
  have hlohi : lo n T ≤ hi n T := by unfold lo hi; split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    by_cases hsT : s ≤ T
    · rw [live, dump_prefix n T 0 s (by omega)]; exact live_sliding n s hn
    · obtain ⟨d, rfl⟩ : ∃ d, s = T + d := ⟨s - T, by omega⟩
      apply length_le (wf_slice ..) (lo n T) (n + 1)
      intro k hk
      have := hget d k (by omega) hk
      omega
  · have hhi2 : lo n T + n ≤ hi n T := by unfold lo hi; split <;> omega
    apply length_le (wf_slice ..) (lo n T + n) 1
    intro k hk
    have := hget n k (Nat.le_refl _) hk
    omega
  · obtain ⟨e, ls, h1, h2, h3, h4⟩ := drop_low (inv_state (dump n T) (T + n)) (Nat.zero_le m)
    -- the levels from m onwards end exactly at T
    have heT : e = T := by
      obtain ⟨p, hp⟩ := inv_dvd h1
      have hTp : T + 2 ^ m = 2 ^ m * 2 ^ (j - m) := by omega
      have l1 : 2 ^ m * 2 ^ (j - m) < 2 ^ m * (p + 2) := by
        rw [Nat.mul_add]; simp at h3; omega
      have l2 : 2 ^ m * (p + 1) < 2 ^ m * (2 ^ (j - m) + 1) := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      have l1 := Nat.lt_of_mul_lt_mul_left l1
      have l2 := Nat.lt_of_mul_lt_mul_left l2
      have : 2 ^ (j - m) = p + 1 := by omega
      rw [this, Nat.mul_add] at hTp
      omega
    subst heT
    have hcount := reads_tight_aux (j - m) h1 (by omega)
    have hbig : ∀ (ls : Levels) i e', e' ≤ e → m ≤ i → Inv (dump n e) i e' ls →
        n * (ls.filterMap id).length ≤ space (ls.filterMap id) := by
      intro ls
      induction ls with
      | nil => intros; simp
      | cons l ls ih =>
        intro i e' he' hmi h
        cases l with
        | none => exact ih (i + 1) e' he' (by omega) h
        | some r =>
          obtain ⟨b, rfl, rfl, h⟩ := h
          have := Nat.two_pow_pos i
          have := ih (i + 1) b (by omega) (by omega) h
          have : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hmi
          have hlen := length_sliding n b (2 ^ i) hn (by omega)
          rw [← dump_prefix n e b (2 ^ i) he'] at hlen
          simp only [List.filterMap_cons, id, List.length_cons, space, Nat.mul_add]
          omega
    have := hbig ls m e (Nat.le_refl _) (Nat.le_refl _) h1
    rw [hcount] at this
    simp only [runs]; omega

/-! ### Read: O(log(N) * log(n_max)) keys -/

theorem runs_small {w M L i e ls} (h : Inv w i e ls) (hL : 2 * M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ e → live w s ≤ M) : ∀ r ∈ ls.filterMap id, r.length ≤ 2 ^ L := by
  induction ls generalizing i e with
  | nil => simp
  | cons l ls ih =>
    cases l with
    | none => exact ih (i := i + 1) h hM
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      have := Nat.two_pow_pos i
      intro x hx
      simp only [List.filterMap_cons, id, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have := length_slice_live w b (2 ^ i)
        have := hM b (by omega)
        have := hM (b + 2 ^ i) (by omega)
        omega
      · exact ih h (fun s hs => hM s (by omega)) x hx

/-- If the collection never had more than `M` keys then reading a key takes
`log2(N+1) * (log2(2M) + 1)`. -/
theorem lookupCost_le (w : Workload) (t M L : Nat) (hL : 2 * M ≤ 2 ^ L)
    (hM : ∀ s, s ≤ t → live w s ≤ M) :
    ∃ c, 2 ^ c ≤ t + 1 ∧ lookupCost (runs (state w t)) ≤ c * (L + 1) :=
  ⟨_, reads_le w t, Lsm.lookupCost_le (runs_small (inv_state w t) hL hM)⟩

theorem lookupCost_tight_aux {a L i e ls} (hL : 2 * 2 ^ a ≤ 2 ^ L)
    (h : Inv (sliding (2 ^ a)) i e ls) :
    (a + 1) * (ls.filterMap id).length ≤ lookupCost (ls.filterMap id) + (a + 1) * (L - i) := by
  induction ls generalizing i e with
  | nil => simp
  | cons l ls ih =>
    cases l with
    | none =>
      have := ih (i := i + 1) h
      have : (a + 1) * (L - (i + 1)) ≤ (a + 1) * (L - i) := Nat.mul_le_mul_left _ (by omega)
      simp only [List.filterMap_cons, id]; omega
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      have := ih h
      simp only [List.filterMap_cons, id, List.length_cons, lookupCost]
      rw [Nat.mul_add (a + 1) _ 1]
      by_cases hi : i < L
      · have e : L - i = (L - (i + 1)) + 1 := by omega
        have := Nat.mul_add (a + 1) (L - (i + 1)) 1
        rw [e]; omega
      · have e : L - i = L - (i + 1) := by omega
        have : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have hlen := length_sliding (2 ^ a) b (2 ^ i) (Nat.two_pow_pos a) (by omega)
        have hpos := Nat.two_pow_pos a
        have := (Nat.le_log2 (by omega)).2 hlen
        rw [e]; omega

/-- There is a workload where the collection never has more than `n+1 = 2^a + 1` keys, but reading a
key takes at least `log2(n) * (log2(N+1) - log2(n) - 1)`. -/
theorem lookupCost_tight (a j : Nat) :
    (∀ t, live (sliding (2 ^ a)) t ≤ 2 ^ a + 1) ∧
    (a + 1) * j ≤ lookupCost (runs (state (sliding (2 ^ a)) (2 ^ j - 1))) + (a + 1) * (a + 1) := by
  refine ⟨fun t => live_sliding _ t (Nat.two_pow_pos a), ?_⟩
  have h1 := lookupCost_tight_aux (L := a + 1) (by rw [two_pow_succ]; omega)
    (inv_state (sliding (2 ^ a)) (2 ^ j - 1))
  have h2 := reads_tight (sliding (2 ^ a)) j
  simp only [reads, runs] at *
  rw [h2] at h1; simpa using h1

/-! ### Lag: O(N) -/

/-- The largest run covers `[0, 2^m)` and everything else comes after that. -/
theorem largest {w ls} (m : Nat) {i e : Nat} (h : Inv w i e ls)
    (h1 : 2 ^ (i + m) ≤ e) (h2 : e < 2 ^ (i + m + 1)) :
    slice w 0 (2 ^ (i + m)) ∈ ls.filterMap id ∧
    ∀ r ∈ ls.filterMap id, r = slice w 0 (2 ^ (i + m)) ∨
      ∃ b l, 2 ^ (i + m) ≤ b ∧ b + l ≤ e ∧ r = slice w b l := by
  induction ls generalizing i e m with
  | nil => simp only [Inv] at h; have := Nat.two_pow_pos (i + m); omega
  | cons l ls ih =>
    have hi := Nat.two_pow_pos i
    have hs := two_pow_succ i
    cases m with
    | zero =>
      have h1 : 2 ^ i ≤ e := h1
      have h2 : e < 2 ^ (i + 1) := h2
      cases l with
      | none =>
        have h : Inv w (i + 1) e ls := h
        obtain ⟨q, hq⟩ := inv_dvd h
        cases q with
        | zero => omega
        | succ q => rw [Nat.mul_add] at hq; omega
      | some r =>
        obtain ⟨b, rfl, rfl, h⟩ := h
        obtain ⟨q, hq⟩ := inv_dvd h
        have hb : b = 0 := by
          cases q with
          | zero => simpa using hq
          | succ q => rw [Nat.mul_add] at hq; omega
        subst hb
        have hnil : ∀ (ls : Levels) i, Inv w i 0 ls → ls.filterMap id = [] := by
          intro ls
          induction ls with
          | nil => simp
          | cons l ls ih =>
            intro i h
            cases l with
            | none => exact ih _ h
            | some r => obtain ⟨b, hb, -⟩ := h; have := Nat.two_pow_pos i; omega
        simp [hnil _ _ h]
    | succ m =>
      have ea : i + (m + 1) = i + 1 + m := by omega
      rw [ea]; rw [ea] at h1 h2
      cases l with
      | none => exact ih m h h1 h2
      | some r =>
        obtain ⟨b, rfl, rfl, h⟩ := h
        have hb : 2 ^ (i + 1 + m) ≤ b := by
          obtain ⟨q, hq⟩ := inv_dvd h
          have hpw : 2 ^ (i + 1 + m) = 2 ^ (i + 1) * 2 ^ m := Nat.pow_add ..
          rw [hpw]; rw [hpw] at h1
          apply Nat.le_of_not_lt
          intro hlt
          rw [hq] at hlt
          have : q + 1 ≤ 2 ^ m := Nat.lt_of_mul_lt_mul_left hlt
          have := Nat.mul_le_mul_left (2 ^ (i + 1)) this
          rw [Nat.mul_add] at this
          omega
        obtain ⟨g1, g2⟩ := ih m h hb (by omega)
        refine ⟨by simp [g1], ?_⟩
        intro r hr
        simp only [List.filterMap_cons, id, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact .inr ⟨b, 2 ^ i, hb, Nat.le_refl _, rfl⟩
        · rcases g2 r hr with h | ⟨b', l, k1, k2, k3⟩
          · exact .inl h
          · exact .inr ⟨b', l, k1, by omega, k3⟩

/-- If key `k` was deleted before time `d` and not touched since,
then by time `2d` it has been removed from storage. -/
theorem lag_le (w : Ops) (d t k : Nat) (hd : 0 < d) (hdel : get (slice w 0 d) k = 0)
    (hunt : ∀ s, d ≤ s → s < t → (w s).key ≠ k) (ht : 2 * d ≤ t) :
    ¬ Present (runs (state w t)) k := by
  rintro ⟨r, hr, hne⟩
  apply hne
  have h1 : 2 ^ t.log2 ≤ t := Nat.log2_self_le (by omega)
  have h2 : t < 2 ^ (t.log2 + 1) := Nat.lt_log2_self
  have h3 := two_pow_succ t.log2
  have := (largest (w := w) (i := 0) t.log2 (inv_state w t) (by simpa using h1) (by simpa using h2)).2 r hr
  rw [Nat.zero_add] at this
  rcases this with rfl | ⟨b, l, k1, k2, rfl⟩
  · obtain ⟨m, hm⟩ : ∃ m, 2 ^ t.log2 = d + m := ⟨2 ^ t.log2 - d, by omega⟩
    rw [hm, get_slice_add, hdel, get_slice_untouched]
    · rfl
    · intro s a b; exact hunt s (by omega) (by omega)
  · apply get_slice_untouched
    intro s a b; exact hunt s (by omega) (by omega)

/-- There is a workload where a key is deleted at time `d = 2^j` but stays in storage until time
`2d`. -/
theorem lag_tight (j t : Nat) (h1 : 2 ^ j < t) (h2 : t < 2 ^ (j + 1)) :
    get (slice (insertThenDelete (2 ^ j)) 0 t) 0 = 0 ∧
    Present (runs (state (insertThenDelete (2 ^ j)) t)) 0 := by
  have hp := Nat.two_pow_pos j
  refine ⟨get_insertThenDelete_after _ _ hp h1, ?_⟩
  have := (largest (i := 0) j (inv_state (insertThenDelete (2 ^ j)) t)
    (by simp; omega) (by simpa using h2)).1
  rw [Nat.zero_add] at this
  refine ⟨_, this, ?_⟩
  rw [get_insertThenDelete_before _ _ hp (Nat.le_refl _)]
  decide

/-! ### Helpers for comparing to versions that allow multiple runs per level -/

theorem space_full {w T i e ls} (hw : Full w T) (h : Inv w i e ls) (he : e ≤ T) :
    space (ls.filterMap id) = e := by
  induction ls generalizing i e with
  | nil => simp only [Inv] at h; subst h; rfl
  | cons l ls ih =>
    cases l with
    | none => exact ih (i := i + 1) h he
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      have := Nat.two_pow_pos i
      have hih := ih h (by omega)
      have hd : 2 ^ i ∣ b := Nat.dvd_trans ⟨2, Nat.pow_succ ..⟩ (inv_dvd h)
      have := hw i b hd he
      simp only [List.filterMap_cons, id, space]
      omega

/-- If `e` is a multiple of `2^m` then the first `m` levels are empty. -/
theorem low_none {w e ls} (m : Nat) {i : Nat} (h : Inv w i e ls) (hd : 2 ^ (i + m) ∣ e) (he : 0 < e) :
    ∃ rest, ls = List.replicate m none ++ rest := by
  induction m generalizing i ls with
  | zero => exact ⟨ls, rfl⟩
  | succ m ih =>
    have hpos := Nat.two_pow_pos i
    have hp := two_pow_succ i
    match ls, h with
    | [], h => have h : e = 0 := h; omega
    | none :: ls, h =>
      have h : Inv w (i + 1) e ls := h
      obtain ⟨rest, rfl⟩ := ih h (by rwa [show i + 1 + m = i + (m + 1) by omega])
      exact ⟨rest, rfl⟩
    | some r :: ls, ⟨b, hb, _, h⟩ =>
      exfalso
      have hd1 : 2 ^ (i + 1) ∣ e := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd
      rw [← hb] at hd1
      have := Nat.le_of_dvd hpos ((Nat.dvd_add_right (inv_dvd h)).1 hd1)
      omega

/-- After `stuck` has shrunk, the first level is empty. -/
theorem stuck_setup (j : Nat) (hj : 2 ≤ j) :
    ∃ rest, (state (stuck j) (2 ^ (j + 1) - 2)).levels = none :: rest ∧
      Present (rest.filterMap id) 0 ∧ space (rest.filterMap id) = 2 ^ (j + 1) - 2 := by
  have hp := two_pow_succ j
  have h4 : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  have hinv := inv_state (stuck j) (2 ^ (j + 1) - 2)
  have hspace := space_full (full_stuck j) hinv (Nat.le_refl _)
  have hlarge := (largest (i := 0) j hinv (by simp; omega) (by simp; omega)).1
  rw [Nat.zero_add] at hlarge
  generalize (state (stuck j) (2 ^ (j + 1) - 2)).levels = ls at *
  cases ls with
  | nil => simp at hlarge
  | cons l ls =>
    cases l with
    | some r =>
      obtain ⟨b, hb, -, h⟩ := hinv
      obtain ⟨q, hq⟩ := inv_dvd h
      simp at hb hq; omega
    | none =>
      refine ⟨ls, rfl, ⟨slice (stuck j) 0 (2 ^ j), hlarge, ?_⟩, hspace⟩
      rw [get_slice_consecutive _ 0 _ 0 true
        (by intro i hi; simp only [stuck]; rw [if_pos (by omega)]), if_pos (by omega)]
      decide

/-- After inserting `2^j - 1` keys, reading takes `1 + 2 + .. + j` steps. -/
theorem lookupCost_insertOnly_aux {ls} (j : Nat) {i e : Nat} (h : Inv insertOnly i e ls)
    (he : e + 2 ^ i = 2 ^ i * 2 ^ j) :
    2 * lookupCost (ls.filterMap id) = j * (2 * i + j + 1) := by
  induction ls generalizing i e j with
  | nil =>
    have := reads_tight_aux j h he
    simp at this
    subst this; simp [lookupCost]
  | cons l ls ih =>
    have hi := Nat.two_pow_pos i
    cases j with
    | zero =>
      have := reads_tight_aux 0 h he
      rw [List.length_eq_zero_iff] at this
      rw [this]; simp [lookupCost]
    | succ j =>
      have hj : 2 ^ i * 2 ^ (j + 1) = 2 * (2 ^ i * 2 ^ j) := by
        rw [two_pow_succ, Nat.mul_left_comm]
      cases l with
      | none =>
        exfalso
        have h : Inv insertOnly (i + 1) e ls := h
        have hd := inv_dvd h
        have hd2 : 2 ^ (i + 1) ∣ 2 ^ i * 2 ^ (j + 1) :=
          ⟨2 ^ j, by rw [two_pow_succ, two_pow_succ, Nat.mul_left_comm, Nat.mul_assoc]⟩
        rw [← he] at hd2
        have := (Nat.dvd_add_right hd).1 hd2
        have := Nat.le_of_dvd hi this
        rw [two_pow_succ] at this; omega
      | some r =>
        obtain ⟨b, rfl, rfl, h⟩ := h
        have := ih j h (by rw [two_pow_succ, Nat.mul_assoc]; omega)
        simp only [List.filterMap_cons, id, lookupCost, length_insertOnly, Nat.log2_two_pow]
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at *
        omega

theorem lookupCost_insertOnly (j : Nat) :
    2 * lookupCost (runs (state insertOnly (2 ^ j - 1))) = j * (j + 1) := by
  have := Nat.two_pow_pos j
  have := lookupCost_insertOnly_aux j (inv_state insertOnly (2 ^ j - 1)) (by simp; omega)
  simpa using this

def toLists (ls : Levels) : List (List Run) := ls.map Option.toList

theorem flatten_toLists (ls : Levels) : (toLists ls).flatten = ls.filterMap id := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [toLists, List.map_cons, List.flatten_cons] at *
    cases l <;> simp [ih]

end Lsm.RunCount

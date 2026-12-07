import Lsm.RunCount

/-!
Algorithm 0: each level has zero or more runs. Whenever level `i` has more than `2^i` keys, merge all the
runs on that level and put the result on level `i+1`, or throw the result away if it's empty.
-/

namespace Lsm.KeyCount

abbrev Levels := List (List Run)

/-- Add a run to the first level (level `i`).
Returns the new levels and the number of entries written.
(When we add a new level we don't need to check that `c` fits. See `small_push`.) -/
def push (mg : Run → Run → Run) : Nat → Levels → Run → Levels × Nat
  | _, [], c => ([[c]], 0)
  | i, l :: ls, c =>
    if space (c :: l) ≤ 2 ^ i then ((c :: l) :: ls, 0)
    else
      let m := mergeAll mg l c
      if m = [] then ([] :: ls, 0)
      else
        let (ls', cost) := push mg (i + 1) ls m
        ([] :: ls', m.length + cost)

structure State where
  /-- Level 0 first. Within each level, newest run first. -/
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

def runs (s : State) : List Run := s.levels.flatten

def reads (s : State) : Nat := (runs s).length

/-! ### Every run is a slice -/

/-- The runs in `l` cover the operations `[a, e)`, except for some gaps where everything cancelled.
Every run covers at least `S` operations. -/
def Arr (w : Workload) (S : Nat) : Nat → List Run → Nat → Prop
  | e, [], a => a = e
  | e, r :: l, a => ∃ x b, x < b ∧ b ≤ e ∧ S ≤ b - x ∧ r = slice w x (b - x) ∧ r ≠ [] ∧
      slice w b (e - b) = [] ∧ Arr w S x l a

theorem arr_facts {w S e l a} (h : Arr w S e l a) :
    a ≤ e ∧ space l ≤ e - a ∧ l.length * S ≤ e - a ∧
    ∀ m, (∀ x b, x ≤ b → b ≤ e → (slice w x (b - x)).length ≤ m) → space l ≤ l.length * m := by
  induction l generalizing e with
  | nil => have h : a = e := h; subst h; simp [space]
  | cons r l ih =>
    obtain ⟨x, b, h1, h2, h3, h4, _, _, h6⟩ := h
    obtain ⟨g1, g2, g3, g4⟩ := ih h6
    have hlen := length_slice w x (b - x)
    rw [← h4] at hlen
    refine ⟨by omega, by simp only [space]; omega, by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
    intro m hm
    have := g4 m (fun x b h1 h2 => hm x b h1 (by omega))
    have := hm x b (by omega) h2
    rw [← h4] at this
    simp only [space, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem arr_merge {w S e l a N} (h : Arr w S e l a) (he : e ≤ N) :
    mergeAll (w.merge N) l (slice w e (N - e)) = slice w a (N - a) := by
  induction l generalizing e with
  | nil => have h : a = e := h; subst h; rfl
  | cons r l ih =>
    obtain ⟨x, b, h1, h2, _, rfl, _, h5, h6⟩ := h
    have hm := merge_slice_gap w x (b - x) (e - b) (N - e)
      (by rw [show x + (b - x) = b by omega]; exact h5)
    rw [show x + (b - x) + (e - b) = e by omega, show e + (N - e) = N by omega,
      show b - x + (e - b) + (N - e) = N - x by omega] at hm
    simp only [mergeAll, List.foldl_cons, hm]
    exact ih h6 (by omega)

theorem arr_gap {w S e l a N} (h : Arr w S e l a) (hl : l ≠ []) (he : e ≤ N)
    (hg : slice w e (N - e) = []) : Arr w S N l a := by
  cases l with
  | nil => exact absurd rfl hl
  | cons r l =>
    obtain ⟨x, b, h1, h2, h3, h4, hne, h5, h6⟩ := h
    refine ⟨x, b, h1, by omega, h3, h4, hne, ?_, h6⟩
    have := slice_gap_add w b (e - b) (N - e) h5 (by rw [show b + (e - b) = e by omega]; exact hg)
    rwa [show e - b + (N - e) = N - b by omega] at this

/-- The number of empty levels at the beginning of the list. -/
def lead : Levels → Nat
  | [] => 0
  | l :: ls => if l = [] then 1 + lead ls else 0

/-- Does a run that starts at time `a` contain leftovers from before time `t0`? -/
def stale (w : Workload) (t0 a : Nat) : Nat := if a < t0 ∧ live w a ≠ 0 then 1 else 0

/-- `ls` are the levels from `i` onwards, and they cover operations `[0, e)`. Every run on level `k`
covers at least `S k` operations. `s` counts stale levels, weighted by the distance to the next
non-empty level. -/
def Cover (w : Workload) (t0 : Nat) (S : Nat → Nat) : Nat → Nat → Levels → Nat → Prop
  | _, e, [], s => slice w 0 e = [] ∧ s = 0
  | i, e, l :: ls, s => ∃ a s', Arr w (S i) e l a ∧ Cover w t0 S (i + 1) a ls s' ∧
      s = s' + if l = [] then 0 else stale w t0 a * (2 + lead ls)

theorem cover_gap {w t0 S i e ls s N} (h : Cover w t0 S i e ls s) (he : e ≤ N)
    (hg : slice w e (N - e) = []) : Cover w t0 S i N ls s := by
  induction ls generalizing i s with
  | nil =>
    refine ⟨?_, h.2⟩
    have := slice_gap_add w 0 e (N - e) h.1 (by rwa [Nat.zero_add])
    rwa [show e + (N - e) = N by omega] at this
  | cons l ls ih =>
    obtain ⟨a, s', h1, h2, h3⟩ := h
    by_cases hl : l = []
    · subst hl
      have h1 : a = e := h1
      subst h1
      exact ⟨N, s', rfl, ih h2, by simpa using h3⟩
    · exact ⟨a, s', arr_gap h1 hl he hg, h2, h3⟩

/-- Each level has at most `2^i` keys. -/
def Small : Nat → Levels → Prop
  | _, [] => True
  | i, l :: ls => space l ≤ 2 ^ i ∧ Small (i + 1) ls

/-- How much each entry on level `i` has saved up to pay for future merges. -/
def credit (K i : Nat) : Nat := (K - i) + if i ≤ K then 2 else 1

def potential (K : Nat) : Nat → Levels → Nat
  | _, [] => 0
  | i, l :: ls => credit K i * space l + potential K (i + 1) ls

theorem length_mergeAll {mg : Run → Run → Run}
    (hmg : ∀ r c, (mg r c).length ≤ r.length + c.length) (l : List Run) (c : Run) :
    (mergeAll mg l c).length ≤ space l + c.length := by
  induction l generalizing c with
  | nil => simp [mergeAll, space]
  | cons r l ih =>
    have := ih (mg r c)
    have := hmg r c
    simp only [mergeAll, List.foldl_cons, space] at *
    omega

/-- All the bookkeeping for a single operation. -/
theorem push_cover {w t0 S N K D B i e ls c s} (h : Cover w t0 S i e ls s) (he : e < N)
    (hc : c = slice w e (N - e)) (hne : c ≠ []) (hSc : S i ≤ N - e)
    (hB : ∀ x b, x ≤ b → b ≤ N → (slice w x (b - x)).length ≤ B)
    (hS : ∀ i x k d, 2 ^ i < x → x ≤ d → k * S i ≤ d → x ≤ k * B → S (i + 1) ≤ d)
    (hs : Small i ls) (hc2 : c.length ≤ 2 ^ i) :
    ∃ s', Cover w t0 S i N (push (w.merge N) i ls c).1 s' ∧
      (t0 ≤ N → (∀ a, a ≤ N → live w a = 0 ∨ t0 ≤ a → 2 * live w a ≤ 2 ^ K) → t0 + live w N ≤ D →
        (push (w.merge N) i ls c).2 + potential K i (push (w.merge N) i ls c).1 + D * s' ≤
          potential K i ls + D * s + credit K i * c.length +
            D * (stale w t0 e * (1 + lead ls))) := by
  have hst : ∀ a, stale w t0 a = 0 ∨ stale w t0 a = 1 := by
    intro a; unfold stale; split <;> simp
  induction ls generalizing i e c s with
  | nil =>
    obtain ⟨h1, rfl⟩ := h
    have hfresh : stale w t0 e = 0 := by simp [stale, live, h1]
    refine ⟨0, ⟨e, 0, ⟨e, N, he, Nat.le_refl _, hSc, hc, hne, ?_, rfl⟩, ⟨h1, rfl⟩, ?_⟩, ?_⟩
    · rw [Nat.sub_self, slice_zero]
    · simp [hfresh]
    · intros; simp [push, potential, space]
  | cons l ls ih =>
    obtain ⟨a, sr, harr, hrest, rfl⟩ := h
    obtain ⟨f1, f2, f3, f4⟩ := arr_facts harr
    have f4 := f4 B (fun x b h1 h2 => hB x b h1 (by omega))
    have hcB : c.length ≤ B := by rw [hc]; exact hB e N (by omega) (Nat.le_refl _)
    have hcl : c.length ≤ N - e := by rw [hc]; exact length_slice ..
    have hm : mergeAll (w.merge N) l c = slice w a (N - a) := by
      rw [hc]; exact arr_merge harr (by omega)
    have hlen := length_mergeAll (w.length_merge N) l c
    simp only [push]
    split
    · -- it fits
      refine ⟨_, ⟨a, sr, ⟨e, N, he, Nat.le_refl _, hSc, hc, hne, ?_, harr⟩, hrest, rfl⟩, ?_⟩
      · rw [Nat.sub_self, slice_zero]
      · intros
        simp only [potential, space, Nat.mul_add, reduceCtorEq, if_false]
        by_cases hl : l = []
        · subst hl
          have harr : a = e := harr
          subst harr
          rcases hst a with h1 | h1 <;>
            simp only [lead, h1, if_true, Nat.mul_add, Nat.mul_zero, Nat.zero_mul, Nat.one_mul,
              Nat.mul_one, Nat.add_zero] <;> omega
        · simp only [if_neg hl, lead]
          rcases hst a with h1 | h1 <;>
            simp only [h1, Nat.mul_add, Nat.mul_zero, Nat.zero_mul, Nat.one_mul, Nat.mul_one,
              Nat.add_zero] <;> omega
    · rename_i hfit
      have hl : l ≠ [] := by
        rintro rfl
        simp [space] at hfit; omega
      simp only [space] at hfit
      have hsp := hs.1
      split
      · -- everything cancelled
        rename_i hnil
        refine ⟨sr, ⟨N, sr, rfl, cover_gap hrest (by omega) (by rw [← hm]; exact hnil), by simp⟩, ?_⟩
        intros
        simp only [potential, space, Nat.mul_zero, Nat.mul_add]
        omega
      · rename_i hnn
        have hSa : S (i + 1) ≤ N - a := by
          apply hS i (c.length + space l) (l.length + 1) (N - a) (by omega) (by omega)
          · rw [Nat.add_mul]; omega
          · rw [Nat.add_mul]; omega
        obtain ⟨s', g1, g2⟩ := ih (i := i + 1) hrest (by omega) hm hnn hSa hs.2
          (by rw [two_pow_succ]; omega)
        refine ⟨s', ⟨N, s', rfl, g1, by simp⟩, ?_⟩
        intro ht0 hn hD
        have g2 := g2 ht0 hn hD
        have hx := Nat.mul_le_mul_left (credit K (i + 1)) hlen
        simp only [potential, space, Nat.mul_zero, Nat.zero_add, if_neg hl, Nat.mul_add] at *
        -- how we pay for the merge
        have pay : (mergeAll (w.merge N) l c).length +
            credit K (i + 1) * (mergeAll (w.merge N) l c).length ≤
            credit K i * space l + credit K i * c.length + D * stale w t0 a := by
          by_cases hK : i ≤ K
          · have : credit K i = credit K (i + 1) + 1 := by
              unfold credit; rw [if_pos hK]; split <;> omega
            rw [this, Nat.add_mul, Nat.add_mul]; omega
          · have e1 : credit K i = 1 := by unfold credit; rw [if_neg hK]; omega
            have e2 : credit K (i + 1) = 1 := by unfold credit; rw [if_neg (by omega)]; omega
            rw [e1, e2]
            have hlive := length_slice_live w a (N - a)
            rw [show a + (N - a) = N by omega, ← hm] at hlive
            rcases hst a with hsa | hsa
            · have ha : live w a = 0 ∨ t0 ≤ a := by
                apply Decidable.byContradiction
                intro hcon
                unfold stale at hsa
                rw [if_pos (by omega)] at hsa
                omega
              have := hn a (by omega) ha
              have := hn N (Nat.le_refl _) (.inr ht0)
              have : 2 ^ (K + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
              rw [two_pow_succ] at this
              omega
            · have : a < t0 := by
                unfold stale at hsa
                split at hsa
                · rename_i h; exact h.1
                · omega
              have : live w a ≤ a := length_slice ..
              rw [hsa]; omega
        rcases hst a with h1 | h1 <;>
          simp only [h1, Nat.mul_add, Nat.mul_zero, Nat.zero_mul, Nat.one_mul, Nat.mul_one,
            Nat.add_zero] at g2 pay ⊢ <;> omega

theorem small_push {mg i ls c} (hmg : ∀ r c, (mg r c).length ≤ r.length + c.length)
    (h : Small i ls) (hc : c.length ≤ 2 ^ i) : Small i (push mg i ls c).1 := by
  induction ls generalizing i c with
  | nil => exact ⟨by simpa [space] using hc, trivial⟩
  | cons l ls ih =>
    simp only [push]
    split
    · rename_i hfit; exact ⟨hfit, h.2⟩
    · split
      · exact ⟨by simp [space], h.2⟩
      · refine ⟨by simp [space], ih h.2 ?_⟩
        have := length_mergeAll hmg l c
        have := h.1
        rw [two_pow_succ]; omega

theorem small_state (w : Workload) (t : Nat) : Small 0 (state w t).levels := by
  induction t with
  | zero => trivial
  | succ t ih => exact small_push (w.length_merge _) ih (by simp [length_slice_one])

theorem slice_one_ne (w : Workload) (t : Nat) : slice w t 1 ≠ [] := by
  intro h
  have := length_slice_one w t
  rw [h] at this
  simp at this

theorem cover_state (w : Workload) (t0 t : Nat) :
    ∃ s, Cover w t0 (fun _ => 0) 0 t (state w t).levels s := by
  induction t with
  | zero => exact ⟨0, slice_zero w 0, rfl⟩
  | succ t ih =>
    obtain ⟨s, h⟩ := ih
    obtain ⟨s', h', -⟩ := push_cover (N := t + 1) (K := 0) (D := 0) (B := t + 1)
      (c := slice w t 1) h (by omega) (by rw [show t + 1 - t = 1 by omega]) (slice_one_ne w t)
      (Nat.zero_le _) (fun x b h1 h2 => by have := length_slice w x (b - x); omega)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (small_state w t) (by simp [length_slice_one])
    exact ⟨s', h'⟩

/-! ### Correctness -/

/-- Reads return the right answer. -/
theorem correct (w : Ops) (t k : Nat) :
    lookup (runs (state w t)) k = get (slice w 0 t) k := by
  have join : ∀ a e, a ≤ e → get (slice w 0 e) k = get (slice w 0 a) k + get (slice w a (e - a)) k := by
    intro a e h
    have := get_slice_add w 0 a (e - a) k
    rwa [show a + (e - a) = e by omega, Nat.zero_add] at this
  have happ : ∀ a b : List Run, lookup (a ++ b) k = lookup a k + lookup b k := by
    intro a b
    induction a with
    | nil => simp [lookup]
    | cons r a ih => simp only [List.cons_append, lookup, ih]; omega
  have harr : ∀ l e a, Arr w 0 e l a → get (slice w 0 e) k = get (slice w 0 a) k + lookup l k := by
    intro l
    induction l with
    | nil => intro e a h; have h : a = e := h; subst h; simp [lookup]
    | cons r l ih =>
      intro e a h
      obtain ⟨x, b, h1, h2, _, rfl, _, h5, h6⟩ := h
      have g1 := ih x a h6
      have g2 := join b e h2
      have g3 := join x b (by omega)
      rw [h5] at g2
      simp only [lookup, get] at *
      omega
  suffices ∀ ls i e s, Cover w 0 (fun _ => 0) i e ls s →
      lookup ls.flatten k = get (slice w 0 e) k by
    obtain ⟨s, h⟩ := cover_state w 0 t
    exact this _ _ _ _ h
  intro ls
  induction ls with
  | nil => intro i e s h; rw [h.1]; rfl
  | cons l ls ih =>
    intro i e s h
    obtain ⟨a, s', h1, h2, -⟩ := h
    have g1 := ih _ _ _ h2
    have g2 := harr l e a h1
    rw [List.flatten_cons, happ]; omega

/-! ### Space: O(n_max * 2^sqrt(2 log(N / n_max))) -/

/-- If runs never have more than `2^m` keys then every run on level `i` covers at least `sp m i`
operations. -/
def sp (m : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => if i < m then 2 ^ i else 2 ^ (i - m) * sp m i

theorem sp_grow (m i x k d : Nat) (h1 : 2 ^ i < x) (h2 : x ≤ d) (h3 : k * sp m i ≤ d)
    (h4 : x ≤ k * 2 ^ m) : sp m (i + 1) ≤ d := by
  simp only [sp]
  split
  · omega
  · have : 2 ^ (i - m) ≤ k := by
      have hp : 2 ^ i = 2 ^ (i - m) * 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
      have : 2 ^ (i - m) * 2 ^ m < k * 2 ^ m := by omega
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right this)
    exact Nat.le_trans (Nat.mul_le_mul_right _ this) h3

theorem cover_sp (w : Workload) (t M m : Nat) (hm : 2 * M ≤ 2 ^ m)
    (hM : ∀ s, s ≤ t → live w s ≤ M) : ∃ s, Cover w 0 (sp m) 0 t (state w t).levels s := by
  induction t with
  | zero => exact ⟨0, slice_zero w 0, rfl⟩
  | succ t ih =>
    obtain ⟨s, h⟩ := ih (fun s hs => hM s (by omega))
    obtain ⟨s', h', -⟩ := push_cover (N := t + 1) (K := 0) (D := 0) (B := 2 ^ m)
      (c := slice w t 1) h (by omega) (by rw [show t + 1 - t = 1 by omega]) (slice_one_ne w t)
      (by simp [sp])
      (fun x b h1 h2 => by
        have := length_slice_live w x (b - x)
        rw [show x + (b - x) = b by omega] at this
        have := hM x (by omega)
        have := hM b h2
        omega)
      (fun i x k d => sp_grow m i x k d) (small_state w t) (by simp [length_slice_one])
    exact ⟨s', h'⟩

theorem arr_span {w S e l a} (h : Arr w S e l a) (hl : l ≠ []) : S ≤ e := by
  cases l with
  | nil => exact absurd rfl hl
  | cons r l => obtain ⟨x, b, h1, h2, h3, _⟩ := h; omega

theorem arr_le {w S e l a} (h : Arr w S e l a) : a ≤ e := (arr_facts h).1

theorem space_aux {w t0 S i e ls s} (h : Cover w t0 S i e ls s) (hs : Small i ls) :
    ∃ q, i ≤ q ∧ space ls.flatten + 2 ^ i ≤ 2 ^ q ∧ (q = i ∨ S (q - 1) ≤ e) := by
  induction ls generalizing i e s with
  | nil => exact ⟨i, Nat.le_refl _, by simp [space], .inl rfl⟩
  | cons l ls ih =>
    obtain ⟨a, s', h1, h2, -⟩ := h
    obtain ⟨q, q1, q2, q3⟩ := ih h2 hs.2
    have hsp := hs.1
    have hp := two_pow_succ i
    have hae := arr_le h1
    rw [List.flatten_cons, space_append]
    rcases q3 with rfl | q3
    · by_cases hl : l = []
      · subst hl
        exact ⟨i, Nat.le_refl _, by simp [space]; omega, .inl rfl⟩
      · exact ⟨i + 1, by omega, by omega, .inr (arr_span h1 hl)⟩
    · exact ⟨q, by omega, by omega, .inr (by omega)⟩

/-- `tri k = 0 + 1 + .. + (k-1) = k * (k-1) / 2` -/
def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + k

theorem tri_eq (k : Nat) : 2 * tri k + k = k * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tri, Nat.add_mul, Nat.mul_add]; omega

theorem sp_eq (m k : Nat) : sp (m + 1) (m + 1 + k) = 2 ^ (m + tri k) := by
  induction k with
  | zero => simp [sp, tri]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [sp, tri]
    rw [if_neg (by omega), ih, ← Nat.pow_add]
    congr 1; omega

/-- If the collection never had more than `M` keys then, rounding `2M` up to `2^(m+1)`, we store less
than `4M * 2^(k+1)` entries, where `k * (k-1) / 2 <= log2(N / 2^m)`. So `k` is at most
`sqrt(2 log2(N/M)) + O(1)`. -/
theorem space_le (w : Workload) (t M m : Nat) (hm : 2 * M ≤ 2 ^ (m + 1))
    (hM : ∀ s, s ≤ t → live w s ≤ M) :
    ∃ k, space (runs (state w t)) < 2 ^ (m + 1 + k + 1) ∧ (k = 0 ∨ 2 ^ (m + tri k) ≤ t) := by
  obtain ⟨s, h⟩ := cover_sp w t M (m + 1) hm hM
  obtain ⟨q, -, q2, q3⟩ := space_aux h (small_state w t)
  have q2 : space (runs (state w t)) + 1 ≤ 2 ^ q := by simpa using q2
  by_cases hq : q ≤ m + 2
  · refine ⟨0, ?_, .inl rfl⟩
    have : 2 ^ q ≤ 2 ^ (m + 1 + 0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, q = m + 1 + k + 1 := ⟨q - (m + 2), by omega⟩
    refine ⟨k, by omega, .inr ?_⟩
    rcases q3 with q3 | q3
    · omega
    · rw [show m + 1 + k + 1 - 1 = m + 1 + k by omega, sp_eq] at q3; exact q3

/-! ### Read: at worst we look at almost every key -/

theorem lookupCost_space (rs : List Run) (h : ∀ r ∈ rs, r ≠ []) : lookupCost rs ≤ space rs := by
  induction rs with
  | nil => simp [lookupCost]
  | cons r rs ih =>
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hr : r.length ≠ 0 := by
      intro h0
      exact h r List.mem_cons_self (List.eq_nil_of_length_eq_zero h0)
    have h1 := Nat.log2_self_le hr
    have h2 := @Nat.lt_two_pow_self r.length.log2
    simp only [lookupCost, space]; omega

theorem runs_ne {w t0 S i e ls s} (h : Cover w t0 S i e ls s) : ∀ r ∈ ls.flatten, r ≠ [] := by
  have harr : ∀ l S e a, Arr w S e l a → ∀ r ∈ l, r ≠ [] := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro S e a h r hr
      obtain ⟨_, _, _, _, _, _, hne, _, h6⟩ := h
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hne
      · exact ih _ _ _ h6 r hr
  induction ls generalizing i e s with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨a, s', h1, h2, -⟩ := h
    intro r hr
    rw [List.flatten_cons, List.mem_append] at hr
    rcases hr with hr | hr
    · exact harr _ _ _ _ h1 r hr
    · exact ih h2 r hr

/-- See `space_le` for what this means. -/
theorem lookupCost_le (w : Workload) (t M m : Nat) (hm : 2 * M ≤ 2 ^ (m + 1))
    (hM : ∀ s, s ≤ t → live w s ≤ M) :
    ∃ k, lookupCost (runs (state w t)) < 2 ^ (m + 1 + k + 1) ∧ (k = 0 ∨ 2 ^ (m + tri k) ≤ t) := by
  obtain ⟨s, h⟩ := cover_state w 0 t
  have := lookupCost_space (runs (state w t)) (runs_ne h)
  obtain ⟨k, h1, h2⟩ := space_le w t M m hm hM
  exact ⟨k, by omega, h2⟩

/-! ### Write: O(log(n)) entries per operation -/

/-- Over a window of `W` operations starting at time `t0`, during which the collection never has
more than `n` keys, we write `log2(2n) + O(1)` entries per operation, plus a constant that doesn't
depend on `W`. -/
theorem write_amp_le (w : Workload) (t0 n L : Nat) (hL : 2 * n ≤ 2 ^ L) :
    ∃ C, ∀ W, (∀ s, t0 ≤ s → s ≤ t0 + W → live w s ≤ n) →
      (state w (t0 + W)).written ≤ (state w t0).written + W * (L + 3) + C := by
  obtain ⟨s0, h0⟩ := cover_state w t0 t0
  refine ⟨potential L 0 (state w t0).levels + (t0 + n) * s0, ?_⟩
  intro W hn
  suffices ∃ s, Cover w t0 (fun _ => 0) 0 (t0 + W) (state w (t0 + W)).levels s ∧
      (state w (t0 + W)).written + potential L 0 (state w (t0 + W)).levels + (t0 + n) * s ≤
        (state w t0).written + potential L 0 (state w t0).levels + (t0 + n) * s0 + W * (L + 3) by
    obtain ⟨s, -, h⟩ := this; omega
  induction W with
  | zero => exact ⟨s0, h0, by simp⟩
  | succ W ih =>
    obtain ⟨s, hs, hw⟩ := ih (fun s h1 h2 => hn s h1 (by omega))
    rw [← Nat.add_assoc] at hn ⊢
    obtain ⟨s', h', hcost⟩ := push_cover (N := t0 + W + 1) (K := L) (D := t0 + n)
      (B := t0 + W + 1) (c := slice w (t0 + W) 1) hs (by omega)
      (by rw [show t0 + W + 1 - (t0 + W) = 1 by omega]) (slice_one_ne w _)
      (Nat.zero_le _) (fun x b h1 h2 => by have := length_slice w x (b - x); omega)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (small_state w (t0 + W)) (by simp [length_slice_one])
    refine ⟨s', h', ?_⟩
    have hcost := hcost (by omega)
      (by intro a h1 h2
          rcases h2 with h2 | h2
          · rw [h2]; simp
          · have := hn a h2 (by omega); omega)
      (by have := hn (t0 + W + 1) (by omega) (Nat.le_refl _); omega)
    have hst : stale w t0 (t0 + W) = 0 := by unfold stale; rw [if_neg (by omega)]
    rw [hst, length_slice_one] at hcost
    have hcr : credit L 0 = L + 2 := by simp [credit]
    rw [hcr] at hcost
    simp only [state, step, Nat.add_mul] at *
    omega

/-- The first `d` levels behave like a binary counter. -/
def Counter (w : Workload) : Nat → Nat → Nat → Levels → Prop
  | 0, i, e, _ => 2 ^ i ∣ e
  | _ + 1, _, e, [] => e = 0
  | d + 1, i, e, [] :: ls => Counter w d (i + 1) e ls
  | d + 1, i, e, [r] :: ls => ∃ b, b + 2 ^ i = e ∧ r = slice w b (2 ^ i) ∧ Counter w d (i + 1) b ls
  | _ + 1, _, _, (_ :: _ :: _) :: _ => False

theorem counter_dvd {w d i e ls} (h : Counter w d i e ls) : 2 ^ i ∣ e := by
  induction d generalizing i e ls with
  | zero => exact h
  | succ d ih =>
    have hd : 2 ^ i ∣ 2 ^ (i + 1) := ⟨2, Nat.pow_succ ..⟩
    match ls, h with
    | [], h => have h : e = 0 := h; subst h; exact Nat.dvd_zero _
    | [] :: ls, h => exact Nat.dvd_trans hd (ih (i := i + 1) (ls := ls) h)
    | [r] :: ls, ⟨b, hb, _, h⟩ =>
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
    have hde := counter_dvd h
    have hlen := length_pulse j i e (by omega) hde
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
    | [] :: ls, h =>
      have h : Counter (pulse j) d (i + 1) e ls := h
      have hfit : space [slice (pulse j) e (2 ^ i)] ≤ 2 ^ i := by simp [space, hlen]
      simp only [push, if_pos hfit]
      refine ⟨⟨e, hN, rfl, h⟩, ?_⟩
      have : charge j N ≤ charge i N := charge_stop (by
        intro hd
        rw [← hN] at hd
        have := Nat.le_of_dvd hpos ((Nat.dvd_add_right (counter_dvd h)).1 hd)
        omega)
      omega
    | [r] :: ls, ⟨b, hb, hr, h'⟩ =>
      subst hb hr
      have hdb := counter_dvd h'
      have hlen1 := length_pulse j (i + 1) b (by omega) hdb
      have hih := ih (e := b) h' (by omega) (by omega)
      have hlen0 := length_pulse j i b (by omega) (Nat.dvd_trans ⟨2, Nat.pow_succ ..⟩ hdb)
      have hdN : 2 ^ (i + 1) ∣ N := by
        rw [← hN, show b + 2 ^ i + 2 ^ i = b + 2 ^ (i + 1) by omega]
        exact Nat.dvd_add hdb (Nat.dvd_refl _)
      simp only [charge, if_pos hdN] at hih
      have hm : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by omega
      rw [hm] at hih hlen1
      subst hN
      have hmerge : mergeAll ((plain (pulse j)).merge (b + 2 ^ i + 2 ^ i))
          [slice (pulse j) b (2 ^ i)] (slice (pulse j) (b + 2 ^ i) (2 ^ i)) =
          slice (pulse j) b (2 ^ i + 2 ^ i) := by
        simp only [mergeAll, List.foldl_cons, List.foldl_nil, merge_slice]
      have hfit : ¬ space [slice (pulse j) (b + 2 ^ i) (2 ^ i), slice (pulse j) b (2 ^ i)] ≤
          2 ^ i := by simp only [space]; omega
      have hnn : slice (pulse j) b (2 ^ i + 2 ^ i) ≠ [] := by
        intro h0; rw [h0] at hlen1; simp at hlen1; omega
      simp only [push, if_neg hfit, hmerge, if_neg hnn]
      refine ⟨hih.1, ?_⟩
      have := hih.2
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
    push (w.merge N) i (RunCount.toLists ls) (slice w e (2 ^ i)) =
      (RunCount.toLists (RunCount.push (w.merge N) ls (slice w e (2 ^ i))).1,
        (RunCount.push (w.merge N) ls (slice w e (2 ^ i))).2) := by
  induction ls generalizing i e with
  | nil => simp [push, RunCount.push, RunCount.toLists]
  | cons l ls ih =>
    have hd := RunCount.inv_dvd h
    cases l with
    | none =>
      have := hw i e hd (by omega)
      simp [push, RunCount.push, RunCount.toLists, space, this]
    | some r =>
      obtain ⟨b, rfl, rfl, h⟩ := h
      have hp : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [two_pow_succ]; omega
      have hpos := Nat.two_pow_pos i
      have hlen := hw (i + 1) b (RunCount.inv_dvd h) (by omega)
      have hih := ih h (by omega)
      have hlen0 := length_slice_add w b (2 ^ i) (2 ^ i)
      rw [hp] at hlen hih
      subst hN
      have hmerge : mergeAll (w.merge (b + 2 ^ i + 2 ^ i))
          [slice w b (2 ^ i)] (slice w (b + 2 ^ i) (2 ^ i)) = slice w b (2 ^ i + 2 ^ i) := by
        simp only [mergeAll, List.foldl_cons, List.foldl_nil, merge_slice]
      have hfit : ¬ space [slice w (b + 2 ^ i) (2 ^ i), slice w b (2 ^ i)] ≤ 2 ^ i := by
        simp only [space]; omega
      have hnn : slice w b (2 ^ i + 2 ^ i) ≠ [] := by
        intro h0; rw [h0] at hlen; simp at hlen; omega
      simp only [RunCount.toLists, List.map_cons, Option.toList_some, push, if_neg hfit, hmerge,
        if_neg hnn, RunCount.push, merge_slice] at *
      rw [hih]; rfl

theorem same_state {w T t} (hw : Full w T) (ht : t ≤ T) :
    (state w t).levels = RunCount.toLists (RunCount.state w t).levels := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have := same_push (N := t + 1) hw (RunCount.inv_state w t) (by simp) ht
    rw [Nat.pow_zero] at this
    simp only [state, step, RunCount.state, RunCount.step, ih (by omega), this]

/-! ### Lag is unbounded -/

theorem stuck_levels (j : Nat) (hj : 2 ≤ j) :
    ∃ rest : Levels, Present rest.flatten 0 ∧ space rest.flatten = 2 ^ (j + 1) - 2 ∧ ∀ m,
      (state (stuck j) (2 ^ (j + 1) - 2 + 2 * m)).levels = [] :: rest ∧
      (state (stuck j) (2 ^ (j + 1) - 2 + 2 * m + 1)).levels = [[(2 ^ j, 1)]] :: rest := by
  obtain ⟨rest, h1, h2, h3⟩ := RunCount.stuck_setup j hj
  have h1 : (state (stuck j) (2 ^ (j + 1) - 2)).levels = [] :: RunCount.toLists rest := by
    rw [same_state (full_stuck j) (Nat.le_refl _), h1]; rfl
  rw [← RunCount.flatten_toLists] at h2 h3
  refine ⟨RunCount.toLists rest, h2, h3, ?_⟩
  generalize RunCount.toLists rest = rest at *
  have odd : ∀ m, (state (stuck j) (2 ^ (j + 1) - 2 + 2 * m)).levels = [] :: rest →
      (state (stuck j) (2 ^ (j + 1) - 2 + 2 * m + 1)).levels = [[(2 ^ j, 1)]] :: rest := by
    intro m hl
    have hop := stuck_loop j hj m false
    simp only [Bool.toNat_false, Nat.add_zero] at hop
    simp only [state, step, hl, slice_one, hop, merge_plain]
    simp [push, space, Op.run, Op.count]
  intro m
  induction m with
  | zero => exact ⟨h1, odd 0 h1⟩
  | succ m ih =>
    have hop := stuck_loop j hj m true
    simp only [Bool.toNat_true] at hop
    have : (state (stuck j) (2 ^ (j + 1) - 2 + 2 * (m + 1))).levels = [] :: rest := by
      rw [show 2 ^ (j + 1) - 2 + 2 * (m + 1) = 2 ^ (j + 1) - 2 + 2 * m + 1 + 1 by omega]
      show (step _ (state (stuck j) (2 ^ (j + 1) - 2 + 2 * m + 1)) _).levels = _
      rw [slice_one, hop, merge_plain]
      simp only [step, ih.2]
      simp [push, space, mergeAll, merge, Op.run, Op.count]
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
    · exact ⟨_, (r3 m).1⟩
    · exact ⟨_, (r3 m).2⟩
  obtain ⟨l, hl⟩ := this
  rw [runs, hl, List.flatten_cons]
  exact ⟨⟨r, List.mem_append_right _ hr, hk⟩, by rw [space_append]; omega⟩

end Lsm.KeyCount

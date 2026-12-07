import Lsm.KeyCount

/-!
The worst case for algorithm 0.

The collection repeatedly replaces a set of `K = 2^(m-1)` keys by a disjoint set of `K` keys. This means
that every run on level `m` or above has exactly `2^m` keys, however many operations it covers. So level
`m+j` doesn't overflow until it has `2^j + 1` runs. So each run on level `m+j+1` covers `2^j + 1` times
as many operations as each run on level `m+j`.

To make reads as slow as possible, we also make sure that the runs on the highest level contain only two
keys each, by going back to almost the same set of keys at the end of each run.
-/

namespace Lsm.KeyCount

/-- The number of operations covered by each run on level `i`. -/
def span (m : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => (2 ^ (i - m) + 1) * span m i

theorem span_pos (m i : Nat) : 0 < span m i := by
  induction i with
  | zero => simp [span]
  | succ i ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem span_lt (m i : Nat) : span m i < span m (i + 1) := by
  have := span_pos m i
  have := Nat.mul_pos (Nat.two_pow_pos (i - m)) this
  simp only [span, Nat.add_mul]; omega

theorem span_mono (m : Nat) {i j : Nat} (h : i ≤ j) : span m i ≤ span m j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases hi : i = j + 1
    · subst hi; exact Nat.le_refl _
    · have := ih (by omega); have := span_lt m j; omega

theorem span_low (m i : Nat) (h : i ≤ m) : span m i = 2 ^ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [span, ih (by omega), show i - m = 0 by omega, two_pow_succ]

theorem span_dvd (m i : Nat) : 2 ^ min i m ∣ span m i := by
  by_cases h : i ≤ m
  · rw [span_low m i h, Nat.min_eq_left h]; exact Nat.dvd_refl _
  · obtain ⟨k, rfl⟩ : ∃ k, i = m + k := ⟨i - m, by omega⟩
    rw [Nat.min_eq_right (by omega)]
    clear h
    induction k with
    | zero => rw [Nat.add_zero, span_low m m (Nat.le_refl _)]; exact Nat.dvd_refl _
    | succ k ih => rw [← Nat.add_assoc]; exact Nat.dvd_mul_left_of_dvd ih _

theorem span_le (m k : Nat) : span m (m + k) ≤ 2 ^ (m + tri (k + 1)) := by
  induction k with
  | zero => rw [Nat.add_zero, span_low m m (Nat.le_refl _)]; simp [tri]
  | succ k ih =>
    rw [← Nat.add_assoc, span, show m + k - m = k by omega]
    have h1 : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
      rw [two_pow_succ]; have := Nat.two_pow_pos k; omega
    have h2 := Nat.mul_le_mul h1 ih
    rw [← Nat.pow_add] at h2
    rw [show m + tri (k + 1 + 1) = k + 1 + (m + tri (k + 1)) by simp only [tri]; omega]
    exact h2

theorem pow_split (m i : Nat) : 2 ^ i = 2 ^ (i - m) * 2 ^ min i m := by
  rw [← Nat.pow_add]; congr 1; omega

/-! ### What the levels look like -/

/-- `l` covers the operations `[a, e)`, with `S` operations per run. -/
def Row (w : Workload) (S : Nat) : Nat → List Run → Nat → Prop
  | e, [], a => a = e
  | e, r :: l, a => ∃ x, x + S = e ∧ r = slice w x S ∧ Row w S x l a

theorem row_length {w S e l a} (h : Row w S e l a) : e = a + l.length * S := by
  induction l generalizing e with
  | nil => have h : a = e := h; subst h; simp
  | cons r l ih =>
    obtain ⟨x, h1, _, h3⟩ := h
    have := ih h3
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem row_merge {w S e l a N} (h : Row w S e l a) (he : e ≤ N) :
    mergeAll (w.merge N) l (slice w e (N - e)) = slice w a (N - a) := by
  induction l generalizing e with
  | nil => have h : a = e := h; subst h; rfl
  | cons r l ih =>
    obtain ⟨x, h1, rfl, h3⟩ := h
    have hm := merge_slice_to w (show x ≤ e by omega) he
    rw [show e - x = S by omega] at hm
    simp only [mergeAll, List.foldl_cons, hm]
    exact ih h3 (by omega)

theorem row_space {w S e l a g n} (h : Row w S e l a) (hg : g ∣ S) (he : g ∣ e)
    (hn : ∀ x, g ∣ x → (slice w x S).length = n) : space l = l.length * n := by
  induction l generalizing e with
  | nil => simp [space]
  | cons r l ih =>
    obtain ⟨x, rfl, rfl, h3⟩ := h
    have hx : g ∣ x := (Nat.dvd_add_left hg).1 he
    have := ih h3 hx
    simp only [space, hn x hx, this, List.length_cons, Nat.add_mul]; omega

/-- The total size of the first `q` runs of `S` operations. -/
def total (w : Workload) (S : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => total w S q + (slice w (q * S) S).length

theorem row_total {w S e l} (h : Row w S e l 0) : space l = total w S l.length := by
  induction l generalizing e with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨x, _, rfl, h3⟩ := h
    have hx := row_length h3
    rw [Nat.zero_add] at hx
    simp only [space, List.length_cons, total, ih h3, hx]; omega

/-- The levels from `i` to `i+d`. -/
def Digits (w : Workload) (m : Nat) : Nat → Nat → Nat → Levels → Prop
  | 0, i, e, ls => (ls = [] ∧ e = 0) ∨ ∃ l, ls = [l] ∧ Row w (span m i) e l 0
  | _ + 1, _, e, [] => e = 0
  | d + 1, i, e, l :: ls => ∃ a, Row w (span m i) e l a ∧ l.length ≤ 2 ^ (i - m) ∧
      Digits w m d (i + 1) a ls

theorem digits_dvd {w m d i e ls} (h : Digits w m d i e ls) : 2 ^ min i m ∣ e := by
  induction d generalizing i e ls with
  | zero =>
    rcases h with ⟨_, rfl⟩ | ⟨l, _, h⟩
    · exact Nat.dvd_zero _
    · rw [row_length h, Nat.zero_add]
      exact Nat.dvd_mul_left_of_dvd (span_dvd m i) _
  | succ d ih =>
    match ls, h with
    | [], h => have h : e = 0 := h; subst h; exact Nat.dvd_zero _
    | l :: ls, ⟨a, h1, _, h3⟩ =>
      rw [row_length h1]
      exact Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (ih h3))
        (Nat.dvd_mul_left_of_dvd (span_dvd m i) _)

/-- Everything we need to know about the workload. `D` is the highest level, and it never has more
than `Q` runs. -/
structure Exact (w : Workload) (m D Q : Nat) : Prop where
  low : ∀ i x, i < D → 2 ^ min i m ∣ x → (slice w x (span m i)).length = 2 ^ min i m
  last : ∀ q, q < Q → slice w (q * span m D) (span m D) ≠ []
  fits : ∀ q, q ≤ Q → total w (span m D) q ≤ 2 ^ D

theorem digits_push {w m D Q d i e N ls} (hw : Exact w m D Q) (h : Digits w m d i e ls)
    (hd : i + d = D) (hN : e + span m i = N) (hQ : N ≤ Q * span m D) :
    Digits w m d i N (push (w.merge N) i ls (slice w e (span m i))).1 := by
  induction d generalizing i e ls with
  | zero =>
    have hi : i = D := by omega
    subst hi
    rcases h with ⟨rfl, rfl⟩ | ⟨l, rfl, h⟩
    · exact .inr ⟨_, rfl, 0, hN, rfl, rfl⟩
    · have he := row_length h
      rw [Nat.zero_add] at he
      have hq : l.length + 1 ≤ Q := by
        have : (l.length + 1) * span m i ≤ Q * span m i := by rw [Nat.add_mul]; omega
        exact Nat.le_of_mul_le_mul_right this (span_pos m i)
      have hrow : Row w (span m i) N (slice w e (span m i) :: l) 0 := ⟨e, hN, rfl, h⟩
      have hfit : space (slice w e (span m i) :: l) ≤ 2 ^ i := by
        rw [row_total hrow]; exact hw.fits _ hq
      simp only [push, if_pos hfit]
      exact .inr ⟨_, rfl, hrow⟩
  | succ d ih =>
    match ls, h with
    | [], h =>
      have h : e = 0 := h
      subst h
      refine ⟨0, ⟨0, hN, rfl, rfl⟩, by have := Nat.two_pow_pos (i - m); simpa using this, ?_⟩
      cases d with
      | zero => exact .inl ⟨rfl, rfl⟩
      | succ d => rfl
    | l :: ls, ⟨a, h1, h2, h3⟩ =>
      have hde : 2 ^ min i m ∣ e := digits_dvd (d := d + 1) (ls := l :: ls) ⟨a, h1, h2, h3⟩
      have hsp := row_space h1 (span_dvd m i) hde (fun x hx => hw.low i x (by omega) hx)
      have hc := hw.low i e (by omega) hde
      have hpos := Nat.two_pow_pos (min i m)
      have hrow : Row w (span m i) N (slice w e (span m i) :: l) a := ⟨e, hN, rfl, h1⟩
      simp only [push]
      split
      · rename_i hfit
        refine ⟨a, hrow, ?_, h3⟩
        simp only [space, hc, hsp] at hfit
        rw [pow_split m i] at hfit
        have : (l.length + 1) * 2 ^ min i m ≤ 2 ^ (i - m) * 2 ^ min i m := by
          rw [Nat.add_mul]; omega
        simpa using Nat.le_of_mul_le_mul_right this hpos
      · rename_i hfit
        have hq : l.length = 2 ^ (i - m) := by
          simp only [space, hc, hsp] at hfit
          rw [pow_split m i] at hfit
          apply Nat.le_antisymm h2
          have : 2 ^ (i - m) * 2 ^ min i m < (l.length + 1) * 2 ^ min i m := by
            rw [Nat.add_mul]; omega
          have := Nat.lt_of_mul_lt_mul_right this
          omega
        have hN' : a + span m (i + 1) = N := by
          have := row_length hrow
          simp only [List.length_cons, hq] at this
          rw [span]; omega
        have hm : mergeAll (w.merge N) l (slice w e (span m i)) = slice w a (span m (i + 1)) := by
          have := row_merge h1 (show e ≤ N by omega)
          rwa [show N - e = span m i by omega, show N - a = span m (i + 1) by omega] at this
        have hnn : slice w a (span m (i + 1)) ≠ [] := by
          by_cases hi : i + 1 < D
          · intro h0
            have := hw.low (i + 1) a hi (digits_dvd h3)
            rw [h0] at this
            have := Nat.two_pow_pos (min (i + 1) m)
            simp at *; omega
          · have hi : i + 1 = D := by omega
            have hd0 : d = 0 := by omega
            subst hd0 hi
            have ha : ∃ q, a = q * span m (i + 1) := by
              rcases h3 with ⟨_, rfl⟩ | ⟨l', _, h⟩
              · exact ⟨0, by simp⟩
              · exact ⟨_, by rw [row_length h, Nat.zero_add]⟩
            obtain ⟨q, rfl⟩ := ha
            apply hw.last
            have : (q + 1) * span m (i + 1) ≤ Q * span m (i + 1) := by rw [Nat.add_mul]; omega
            have := Nat.le_of_mul_le_mul_right this (span_pos m (i + 1))
            omega
        simp only [hm, if_neg hnn]
        exact ⟨N, rfl, by simp, ih h3 (by omega) hN'⟩

theorem digits_state {w m D Q} (hw : Exact w m D Q) (t : Nat) (ht : t ≤ Q * span m D) :
    Digits w m D 0 t (state w t).levels := by
  induction t with
  | zero =>
    cases D with
    | zero => exact .inl ⟨rfl, rfl⟩
    | succ D => rfl
  | succ t ih => exact digits_push hw (ih (by omega)) (by omega) rfl ht

/-- There are at least `N / span D` runs. -/
theorem digits_count {w m d i e ls} (h : Digits w m d i e ls) :
    e ≤ ls.flatten.length * span m (i + d) := by
  induction d generalizing i e ls with
  | zero =>
    rcases h with ⟨rfl, rfl⟩ | ⟨l, rfl, h⟩
    · simp
    · rw [row_length h]; simp
  | succ d ih =>
    match ls, h with
    | [], h => have h : e = 0 := h; subst h; simp
    | l :: ls, ⟨a, h1, _, h3⟩ =>
      have := ih h3
      rw [show i + 1 + d = i + (d + 1) by omega] at this
      have := Nat.mul_le_mul_left l.length (span_mono m (show i ≤ i + (d + 1) by omega))
      rw [row_length h1, List.flatten_cons, List.length_append, Nat.add_mul]
      omega

/-- If the runs on the highest level also have `2^m` keys then we store at least `2^m * N / span D`
entries. -/
theorem digits_space {w m D Q d i e ls} (hw : Exact w m D Q) (hmD : m ≤ D)
    (hlast : ∀ x, 2 ^ m ∣ x → (slice w x (span m D)).length = 2 ^ m)
    (h : Digits w m d i e ls) (hd : i + d = D) : 2 ^ m * e ≤ space ls.flatten * span m D := by
  induction d generalizing i e ls with
  | zero =>
    have hi : i = D := by omega
    subst hi
    rcases h with ⟨rfl, rfl⟩ | ⟨l, rfl, h⟩
    · simp
    · have hde := digits_dvd (d := 0) (i := i) (ls := [l]) (.inr ⟨l, rfl, h⟩)
      have hsd := span_dvd m i
      rw [Nat.min_eq_right hmD] at hde hsd
      have := row_space h hsd hde hlast
      rw [row_length h]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, this, Nat.zero_add]
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m)]
      exact Nat.le_refl _
  | succ d ih =>
    match ls, h with
    | [], h => have h : e = 0 := h; subst h; simp
    | l :: ls, ⟨a, h1, h2, h3⟩ =>
      have g1 := ih h3 (by omega)
      have hde := digits_dvd (d := d + 1) (ls := l :: ls) ⟨a, h1, h2, h3⟩
      have hsp := row_space h1 (span_dvd m i) hde (fun x hx => hw.low i x (by omega) hx)
      have g2 : 2 ^ m * span m i ≤ 2 ^ min i m * span m D := by
        by_cases hi : i ≤ m
        · rw [span_low m i hi, Nat.min_eq_left hi, Nat.mul_comm]
          have := span_mono m hmD
          rw [span_low m m (Nat.le_refl _)] at this
          exact Nat.mul_le_mul_left _ this
        · rw [Nat.min_eq_right (by omega)]
          exact Nat.mul_le_mul_left _ (span_mono m (by omega))
      have g3 := Nat.mul_le_mul_left l.length g2
      rw [row_length h1, List.flatten_cons, space_append, Nat.add_mul, hsp, Nat.mul_add,
        Nat.mul_left_comm (2 ^ m), Nat.mul_assoc l.length]
      omega

/-! ### The workload -/

/-- At the end of block `b` the collection contains keys `[start b, start b + K)`. Every `B`
blocks we return to the base set, which shifts by one key each time (up to `P` times). -/
def start (K B P b : Nat) : Nat :=
  if b % B = 0 then K + min (b / B) P else 2 * K + P + b * K

/-- Block `b` inserts the keys for the end of block `b+1` and then deletes the keys for block `b`.
The first block doesn't have anything to delete, so it inserts some extra keys instead. -/
def swap (K B P : Nat) : Ops := fun t =>
  let b := t / (2 * K)
  let o := t % (2 * K)
  if o < K then ⟨start K B P (b + 1) + o, true⟩
  else if b = 0 then ⟨o - K, true⟩
  else ⟨start K B P b + (o - K), false⟩

theorem start_ge (K B P b : Nat) : K ≤ start K B P b := by
  unfold start
  split
  · exact Nat.le_add_right ..
  · omega

section
variable (K B P : Nat) (hK : 0 < K)
include hK

theorem swap_div (b o : Nat) (ho : o < 2 * K) :
    (2 * K * b + o) / (2 * K) = b ∧ (2 * K * b + o) % (2 * K) = o := by
  constructor
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ho]

theorem swap_insert (b o : Nat) (ho : o < K) :
    swap K B P (2 * K * b + o) = ⟨start K B P (b + 1) + o, true⟩ := by
  obtain ⟨h1, h2⟩ := swap_div K hK b o (by omega)
  simp only [swap, h1, h2, if_pos ho]

theorem swap_extra (o : Nat) (ho : o < K) : swap K B P (K + o) = ⟨0 + o, true⟩ := by
  obtain ⟨h1, h2⟩ := swap_div K hK 0 (K + o) (by omega)
  rw [Nat.mul_zero, Nat.zero_add] at h1 h2
  simp only [swap, h1, h2]
  rw [if_neg (by omega)]
  simp

theorem swap_delete (b o : Nat) (ho : o < K) :
    swap K B P (2 * K * (b + 1) + K + o) = ⟨start K B P (b + 1) + o, false⟩ := by
  obtain ⟨h1, h2⟩ := swap_div K hK (b + 1) (K + o) (by omega)
  rw [Nat.add_assoc]
  simp only [swap, h1, h2]
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem get_swap (c k : Nat) :
    get (slice (swap K B P) 0 (2 * K * (c + 1))) k =
      (if start K B P (c + 1) ≤ k ∧ k < start K B P (c + 1) + K then 1 else 0) +
      (if k < K then 1 else 0) := by
  induction c with
  | zero =>
    rw [show 2 * K * (0 + 1) = K + K by omega, get_slice_add,
      get_slice_consecutive _ 0 K (start K B P 1) true (by
        intro i hi
        have := swap_insert K B P hK 0 i hi
        rwa [Nat.mul_zero] at this),
      get_slice_consecutive _ (0 + K) K 0 true (by
        intro i hi; rw [Nat.zero_add]; exact swap_extra K B P hK i hi)]
    simp [Op.count]
  | succ c ih =>
    rw [show 2 * K * (c + 1 + 1) = 2 * K * (c + 1) + (K + K) by rw [Nat.mul_add _ (c + 1)]; omega,
      get_slice_add, ih, get_slice_add, Nat.zero_add,
      get_slice_consecutive _ _ K (start K B P (c + 1 + 1)) true
        (fun i hi => swap_insert K B P hK (c + 1) i hi),
      get_slice_consecutive _ _ K (start K B P (c + 1)) false
        (fun i hi => swap_delete K B P hK c i hi)]
    simp only [Op.count]
    grind

/-- The difference between two blocks. -/
theorem get_swap_between (b d k : Nat) :
    get (slice (swap K B P) (2 * K * (b + 1)) (2 * K * d)) k =
      (if start K B P (b + 1 + d) ≤ k ∧ k < start K B P (b + 1 + d) + K then 1 else 0) -
      (if start K B P (b + 1) ≤ k ∧ k < start K B P (b + 1) + K then 1 else 0) := by
  have h := get_slice_add (swap K B P) 0 (2 * K * (b + 1)) (2 * K * d) k
  rw [Nat.zero_add, ← Nat.mul_add, show b + 1 + d = b + d + 1 by omega, get_swap K B P hK,
    get_swap K B P hK] at h
  rw [show b + 1 + d = b + d + 1 by omega]
  omega

theorem length_swap (b d : Nat) (hd : 0 < d)
    (hdis : 0 < b → start K B P b + K ≤ start K B P (b + d) ∨
      start K B P (b + d) + K ≤ start K B P b) :
    (slice (swap K B P) (2 * K * b) (2 * K * d)).length = 2 * K := by
  cases b with
  | zero =>
    obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
    have hst := start_ge K B P (c + 1)
    rw [Nat.mul_zero]
    have h1 := length_ge_two (wf_slice (swap K B P) 0 (2 * K * (c + 1))) 0 K
      (start K B P (c + 1)) K (by omega)
      (by intro k _ hk; rw [get_swap K B P hK, if_neg (by omega), if_pos (by omega)]; decide)
      (by intro k k1 k2; rw [get_swap K B P hK, if_pos ⟨k1, k2⟩, if_neg (by omega)]; decide)
    have h2 := length_le_two_intervals (wf_slice (swap K B P) 0 (2 * K * (c + 1))) 0 K
      (start K B P (c + 1)) K (by omega)
      (by intro k hk; rw [get_swap K B P hK] at hk; grind)
    omega
  | succ b =>
    have hdis := hdis (by omega)
    have hne : ∀ k, get (slice (swap K B P) (2 * K * (b + 1)) (2 * K * d)) k ≠ 0 ↔
        (start K B P (b + 1) ≤ k ∧ k < start K B P (b + 1) + K) ∨
        (start K B P (b + 1 + d) ≤ k ∧ k < start K B P (b + 1 + d) + K) := by
      intro k
      rw [get_swap_between K B P hK]
      grind
    rcases hdis with hdis | hdis
    · have h1 := length_ge_two (wf_slice (swap K B P) (2 * K * (b + 1)) (2 * K * d)) _ K _ K hdis
        (fun k k1 k2 => (hne k).2 (.inl ⟨k1, k2⟩)) (fun k k1 k2 => (hne k).2 (.inr ⟨k1, k2⟩))
      have h2 := length_le_two_intervals (wf_slice (swap K B P) (2 * K * (b + 1)) (2 * K * d)) _ K _ K
        hdis (fun k hk => (hne k).1 hk)
      omega
    · have h1 := length_ge_two (wf_slice (swap K B P) (2 * K * (b + 1)) (2 * K * d)) _ K _ K hdis
        (fun k k1 k2 => (hne k).2 (.inr ⟨k1, k2⟩)) (fun k k1 k2 => (hne k).2 (.inl ⟨k1, k2⟩))
      have h2 := length_le_two_intervals (wf_slice (swap K B P) (2 * K * (b + 1)) (2 * K * d)) _ K _ K
        hdis (fun k hk => ((hne k).1 hk).symm)
      omega

omit hK in
/-- Less than `B` blocks apart, the sets of keys are disjoint. -/
theorem start_disjoint (b d : Nat) (hd : 0 < d) (hdB : d < B) :
    start K B P b + K ≤ start K B P (b + d) ∨ start K B P (b + d) + K ≤ start K B P b := by
  have hmul : (b + d) * K = b * K + d * K := Nat.add_mul ..
  have hdK : K ≤ d * K := Nat.le_mul_of_pos_left K hd
  unfold start
  by_cases h1 : b % B = 0
  · by_cases h2 : (b + d) % B = 0
    · exfalso
      have h3 : B ∣ d := (Nat.dvd_add_right (Nat.dvd_of_mod_eq_zero h1)).1 (Nat.dvd_of_mod_eq_zero h2)
      have := Nat.le_of_dvd hd h3
      omega
    · rw [if_pos h1, if_neg h2]; left; omega
  · by_cases h2 : (b + d) % B = 0
    · rw [if_neg h1, if_pos h2]; right; omega
    · rw [if_neg h1, if_neg h2]; left; omega

/-- The collection never has more than `4K` keys. -/
theorem live_swap (t : Nat) : live (swap K B P) t ≤ 4 * K := by
  have e := Nat.div_add_mod t (2 * K)
  have hm := Nat.mod_lt t (show 2 * K > 0 by omega)
  generalize t / (2 * K) = b at *
  generalize t % (2 * K) = o at *
  subst e
  have h1 := length_slice_add (swap K B P) 0 (2 * K * b) o
  have h2 := length_slice (swap K B P) (0 + 2 * K * b) o
  have h3 : (slice (swap K B P) 0 (2 * K * b)).length ≤ 2 * K := by
    cases b with
    | zero => rw [Nat.mul_zero, slice_zero]; simp
    | succ b =>
      have := length_swap K B P hK 0 (b + 1) (by omega) (by omega)
      rw [Nat.mul_zero] at this; omega
  rw [live]; omega

end

/-- Small aligned slices don't contain any cancellations. -/
theorem length_swap_small (u B P i x : Nat) (hi : i ≤ u) (hd : 2 ^ i ∣ x) :
    (slice (swap (2 ^ u) B P) x (2 ^ i)).length = 2 ^ i := by
  have hK := Nat.two_pow_pos u
  obtain ⟨q, o, ho, hx⟩ := pulse_cases u x
  obtain ⟨p, hp⟩ := Nat.pow_dvd_pow 2 hi
  have hdj : 2 ^ i ∣ 2 ^ u := ⟨p, hp⟩
  have hdq : 2 ^ i ∣ 2 * 2 ^ u * q := Nat.dvd_trans hdj ⟨2 * q, by
    rw [Nat.mul_comm 2, Nat.mul_assoc]⟩
  have hdo : 2 ^ i ∣ o := by
    rcases hx with rfl | rfl
    · exact (Nat.dvd_add_right hdq).1 hd
    · exact (Nat.dvd_add_right (Nat.dvd_add hdq hdj)).1 hd
  have hfit : o + 2 ^ i ≤ 2 ^ u := by
    obtain ⟨x, rfl⟩ := hdo
    rw [hp] at ho ⊢
    have := Nat.mul_le_mul_left (2 ^ i) (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left ho))
    rwa [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
  rcases hx with rfl | rfl
  · apply length_consecutive _ _ _ (start (2 ^ u) B P (q + 1) + o)
    intro y hy
    rw [Nat.add_assoc, swap_insert (2 ^ u) B P hK q (o + y) (by omega)]
    simp only; omega
  · cases q with
    | zero =>
      apply length_consecutive _ _ _ o
      intro y hy
      rw [Nat.mul_zero, Nat.zero_add, Nat.add_assoc, swap_extra (2 ^ u) B P hK (o + y) (by omega)]
      simp only; omega
    | succ q =>
      apply length_consecutive _ _ _ (start (2 ^ u) B P (q + 1) + o)
      intro y hy
      rw [Nat.add_assoc _ o y, swap_delete (2 ^ u) B P hK q (o + y) (by omega)]
      simp only; omega

/-- Runs on level `i` have `2^min(i,m)` keys, so long as they cover less than `B` blocks. -/
theorem swap_low (u B P i x : Nat) (hB : span (u + 1) i < 2 ^ (u + 1) * B)
    (hd : 2 ^ min i (u + 1) ∣ x) :
    (slice (swap (2 ^ u) B P) x (span (u + 1) i)).length = 2 ^ min i (u + 1) := by
  have hs := two_pow_succ u
  by_cases hi : i ≤ u
  · rw [Nat.min_eq_left (by omega)] at hd ⊢
    rw [span_low _ _ (by omega)]
    exact length_swap_small u B P i x hi hd
  · rw [Nat.min_eq_right (by omega)] at hd ⊢
    obtain ⟨b, rfl⟩ := hd
    obtain ⟨d, hd⟩ := span_dvd (u + 1) i
    rw [Nat.min_eq_right (by omega)] at hd
    rw [hd] at hB ⊢
    have hdB : d < B := Nat.lt_of_mul_lt_mul_left hB
    have hdpos : 0 < d := by
      have := span_pos (u + 1) i
      rw [hd] at this
      exact Nat.pos_of_mul_pos_left this
    rw [hs]
    exact length_swap (2 ^ u) B P (Nat.two_pow_pos u) b d hdpos
      (fun _ => start_disjoint (2 ^ u) B P b d hdpos hdB)

/-! ### Space is tight -/

/-- There is a workload where the collection never has more than `M = 4 * 2^u` keys, but after
`N <= 2^(u + 1 + k + k*(k+1)/2)` operations we store `2^(u + 1 + k)` entries.
So we store `M * 2^sqrt(2 log(N/M))` entries, up to lower order terms in the exponent. -/
theorem space_tight (u k : Nat) : ∃ (w : Ops) (N : Nat),
    N ≤ 2 ^ (u + 1 + k + tri (k + 1)) ∧ (∀ t, live w t ≤ 4 * 2 ^ u) ∧
    2 ^ (u + 1 + k) ≤ space (runs (state w N)) := by
  generalize hD : u + 1 + k = D
  have hpos := span_pos (u + 1) D
  have hB : ∀ i, i ≤ D → span (u + 1) i < 2 ^ (u + 1) * (span (u + 1) D + 1) := by
    intro i hi
    have h1 := span_mono (u + 1) hi
    have h2 : 1 * (span (u + 1) D + 1) ≤ 2 ^ (u + 1) * (span (u + 1) D + 1) :=
      Nat.mul_le_mul_right _ (Nat.two_pow_pos _)
    omega
  generalize hw : swap (2 ^ u) (span (u + 1) D + 1) 0 = w
  have hlow : ∀ i x, i ≤ D → 2 ^ min i (u + 1) ∣ x →
      (slice w x (span (u + 1) i)).length = 2 ^ min i (u + 1) := by
    intro i x hi hd; rw [← hw]; exact swap_low u _ 0 i x (hB i hi) hd
  have hlast : ∀ x, 2 ^ (u + 1) ∣ x → (slice w x (span (u + 1) D)).length = 2 ^ (u + 1) := by
    intro x hx
    have := hlow D x (Nat.le_refl _) (by rwa [Nat.min_eq_right (by omega)])
    rwa [Nat.min_eq_right (by omega)] at this
  have hdvd : ∀ q, 2 ^ (u + 1) ∣ q * span (u + 1) D := by
    intro q
    have := span_dvd (u + 1) D
    rw [Nat.min_eq_right (by omega)] at this
    exact Nat.dvd_mul_left_of_dvd this _
  have hexact : Exact w (u + 1) D (2 ^ k) := by
    refine ⟨fun i x hi => hlow i x (by omega), ?_, ?_⟩
    · intro q _ h0
      have := hlast _ (hdvd q)
      rw [h0] at this
      have := Nat.two_pow_pos (u + 1)
      simp at *; omega
    · intro q hq
      have ht : total w (span (u + 1) D) q = q * 2 ^ (u + 1) := by
        clear hq
        induction q with
        | zero => simp [total]
        | succ q ih => rw [total, ih, hlast _ (hdvd q), Nat.add_mul]; omega
      rw [ht, ← hD, Nat.pow_add 2 (u + 1) k, Nat.mul_comm (2 ^ (u + 1))]
      exact Nat.mul_le_mul_right _ hq
  refine ⟨w, 2 ^ k * span (u + 1) D, ?_, ?_, ?_⟩
  · have := span_le (u + 1) k
    rw [hD] at this
    have := Nat.mul_le_mul_left (2 ^ k) this
    rw [← Nat.pow_add] at this
    rwa [← hD, show u + 1 + k + tri (k + 1) = k + (u + 1 + tri (k + 1)) by omega, hD]
  · intro t; rw [← hw]; exact live_swap _ _ _ (Nat.two_pow_pos u) t
  · have h := digits_space hexact (by omega) hlast (digits_state hexact _ (Nat.le_refl _)) (by omega)
    rw [← Nat.mul_assoc, ← Nat.pow_add, hD] at h
    exact Nat.le_of_mul_le_mul_right h hpos

/-! ### Read is tight -/

/-- There is a workload where the collection never has more than `M = 4 * 2^u` keys, but after
`N <= 2^(2u + 1 + k + (k+1)*(k+2)/2)` operations there are at least `2^(u + k)` runs.
So we have to look at `M * 2^sqrt(2 log(N/M^2))` keys, up to lower order terms in the exponent. -/
theorem reads_tight (u k : Nat) : ∃ (w : Ops) (N : Nat),
    N ≤ 2 ^ (2 * u + 1 + k + tri (k + 2)) ∧ (∀ t, live w t ≤ 4 * 2 ^ u) ∧
    2 ^ (u + k) ≤ reads (state w N) ∧ 2 ^ (u + k) ≤ lookupCost (runs (state w N)) := by
  generalize hD : u + 1 + (k + 1) = D
  have hK := Nat.two_pow_pos u
  have hs := two_pow_succ u
  have hpos := span_pos (u + 1) D
  obtain ⟨B, hB⟩ := span_dvd (u + 1) D
  rw [Nat.min_eq_right (by omega)] at hB
  have hBpos : 0 < B := by rw [hB] at hpos; exact Nat.pos_of_mul_pos_left hpos
  generalize hQ : 2 ^ (u + k) = Q
  have hbase : ∀ p, start (2 ^ u) B (Q + 1) (p * B) = 2 ^ u + min p (Q + 1) := by
    intro p
    unfold start
    rw [if_pos (Nat.mul_mod_left p B), Nat.mul_div_cancel _ hBpos]
  -- each run on the highest level contains two keys
  have hget : ∀ p, 0 < p → p < Q → ∀ k,
      get (slice (swap (2 ^ u) B (Q + 1)) (p * span (u + 1) D) (span (u + 1) D)) k =
      (if 2 ^ u + p + 1 ≤ k ∧ k < 2 ^ u + p + 1 + 2 ^ u then 1 else 0) -
      (if 2 ^ u + p ≤ k ∧ k < 2 ^ u + p + 2 ^ u then 1 else 0) := by
    intro p hp hpQ k
    obtain ⟨b, hb⟩ : ∃ b, p * B = b + 1 := ⟨p * B - 1, by
      have := Nat.mul_pos hp hBpos; omega⟩
    have h1 := hbase p
    have h2 := hbase (p + 1)
    rw [Nat.add_mul, Nat.one_mul] at h2
    have h := get_swap_between (2 ^ u) B (Q + 1) hK b B k
    rw [← hb, h1, h2, ← hs, ← hB, show 2 ^ (u + 1) * (p * B) = p * span (u + 1) D by
      rw [hB, Nat.mul_left_comm]] at h
    rw [h, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    rw [show 2 ^ u + (p + 1) = 2 ^ u + p + 1 by omega]
  have hfirst : (slice (swap (2 ^ u) B (Q + 1)) (0 * span (u + 1) D) (span (u + 1) D)).length =
      2 * 2 ^ u := by
    have := length_swap (2 ^ u) B (Q + 1) hK 0 B hBpos (by omega)
    rwa [Nat.mul_zero, ← hs, ← hB, hs, ← Nat.zero_mul (span (u + 1) D)] at this
  have hlen : ∀ p, 0 < p → p < Q →
      (slice (swap (2 ^ u) B (Q + 1)) (p * span (u + 1) D) (span (u + 1) D)).length ≤ 2 := by
    intro p hp hpQ
    apply length_le_two_intervals (wf_slice ..) (2 ^ u + p) 1 (2 ^ u + p + 2 ^ u) 1 (by omega)
    intro k hk
    rw [hget p hp hpQ] at hk
    grind
  have hexact : Exact (swap (2 ^ u) B (Q + 1)) (u + 1) D Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro i x hi hd
      apply swap_low u B (Q + 1) i x _ hd
      rw [← hB]
      have h1 := span_mono (u + 1) (show i + 1 ≤ D by omega)
      have h2 := span_lt (u + 1) i
      omega
    · intro q hq h0
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · rw [h0] at hfirst; simp at hfirst; omega
      · have := hget q hqpos hq (2 ^ u + q)
        rw [h0, if_neg (by omega), if_pos (by omega)] at this
        simp [get] at this
    · intro q hq
      have ht : total (swap (2 ^ u) B (Q + 1)) (span (u + 1) D) q ≤ 2 * 2 ^ u + 2 * q := by
        induction q with
        | zero => simp [total]
        | succ q ih =>
          have ih := ih (by omega)
          rcases Nat.eq_zero_or_pos q with rfl | hqpos
          · simp only [total, hfirst]; omega
          · have := hlen q hqpos (by omega)
            rw [total]; omega
      have h1 : 2 ^ D = 2 * (2 * 2 ^ (u + k)) := by
        rw [← two_pow_succ, ← two_pow_succ]; congr 1; omega
      have h2 : 2 ^ u ≤ 2 ^ (u + k) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hdig := digits_state hexact (Q * span (u + 1) D) (Nat.le_refl _)
  have hcount := digits_count hdig
  rw [Nat.zero_add] at hcount
  have hreads : Q ≤ reads (state (swap (2 ^ u) B (Q + 1)) (Q * span (u + 1) D)) :=
    Nat.le_of_mul_le_mul_right hcount hpos
  refine ⟨swap (2 ^ u) B (Q + 1), Q * span (u + 1) D, ?_, live_swap _ _ _ hK, hreads, ?_⟩
  · have h1 := span_le (u + 1) (k + 1)
    rw [hD] at h1
    have h2 := Nat.mul_le_mul_left Q h1
    rw [← hQ, ← Nat.pow_add] at h2
    have htri : tri (k + 2) = tri (k + 1 + 1) := rfl
    rw [← hQ, htri, show 2 * u + 1 + k + tri (k + 1 + 1) = u + k + (u + 1 + tri (k + 1 + 1)) by omega]
    exact h2
  · have : ∀ rs : List Run, rs.length ≤ lookupCost rs := by
      intro rs
      induction rs with
      | nil => simp
      | cons r rs ih => simp only [List.length_cons, lookupCost]; omega
    exact Nat.le_trans hreads (this _)

end Lsm.KeyCount

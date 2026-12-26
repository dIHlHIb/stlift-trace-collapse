import STliFT.Ring
/-!
# Order, complex numbers and finite sums
-/
namespace STliFT
open CRing

theorem comb {R : Type} [CRing R] {a b c d : R} (h : c = d) (e : a + -b + -(c + -d) = 0) : a = b := by
  subst h
  have e2 : a + -b = 0 := by rw [← e]; cring
  have := eq_neg_of_add ((add_comm _ _).trans e2)
  rw [this, neg_neg]

theorem comb_mul {R : Type} [CRing R] {a b c d : R} (k : R) (h : c = d)
    (e : a + -b + -(k * c + -(k * d)) = 0) : a = b := comb (congrArg (k * ·) h) e

/-! ## Order -/
section Order
variable {K : Type} [OrderedField K]
open OrderedField

theorem pos_comb {a b p : K} (h : 0 < p) (e : b + -a = p) : a < b := by
  have := add_lt_add_left 0 p a h
  rwa [add_zero, ← e, show a + (b + -a) = b by cring] at this
theorem sub_pos {a b : K} (h : a < b) : 0 < b + -a := by
  have := add_lt_add_left a b (-a) h
  rwa [neg_add_self, add_comm] at this
theorem nonneg_comb {a b p : K} (h : 0 ≤ p) (e : b + -a = p) : a ≤ b := by
  rcases h with h | h
  · exact Or.inl (pos_comb h e)
  · right; subst h; exact comb e.symm (by cring)
theorem sub_nonneg {a b : K} (h : a ≤ b) : 0 ≤ b + -a := by
  rcases h with h | h
  · exact Or.inl (sub_pos h)
  · subst h; right; rw [add_neg]
theorem le_refl (a : K) : a ≤ a := Or.inr rfl
theorem le_of_lt {a b : K} (h : a < b) : a ≤ b := Or.inl h
theorem le_of_eq {a b : K} (h : a = b) : a ≤ b := Or.inr h
theorem lt_of_lt_of_le {a b c : K} (h : a < b) (h2 : b ≤ c) : a < c := by
  rcases h2 with h2 | h2
  · exact lt_trans _ _ _ h h2
  · exact h2 ▸ h
theorem lt_of_le_of_lt {a b c : K} (h : a ≤ b) (h2 : b < c) : a < c := by
  rcases h with h | h
  · exact lt_trans _ _ _ h h2
  · exact h ▸ h2
theorem le_trans {a b c : K} (h : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases h with h | h
  · exact Or.inl (lt_of_lt_of_le h h2)
  · exact h ▸ h2
theorem ne_of_gt {a : K} (h : 0 < a) : a ≠ 0 := fun e => lt_irrefl a (by rw [e] at h ⊢; exact h)
theorem le_total (a b : K) : a ≤ b ∨ b ≤ a := by
  rcases lt_total a b with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
theorem not_lt_of_le {a b : K} (h : a ≤ b) : ¬ b < a := fun h2 => lt_irrefl _ (lt_of_le_of_lt h h2)
theorem le_antisymm {a b : K} (h : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases h with h | h
  · exact absurd h (not_lt_of_le h2)
  · exact h

theorem add_pos {a b : K} (h : 0 < a) (h2 : 0 < b) : 0 < a + b :=
  lt_trans _ _ _ h (pos_comb h2 (by cring))
theorem add_pos_of_pos_of_nonneg {a b : K} (h : 0 < a) (h2 : 0 ≤ b) : 0 < a + b :=
  lt_of_lt_of_le h (nonneg_comb h2 (by cring))
theorem add_pos_of_nonneg_of_pos {a b : K} (h : 0 ≤ a) (h2 : 0 < b) : 0 < a + b :=
  lt_of_lt_of_le h2 (nonneg_comb h (by cring))
theorem add_nonneg {a b : K} (h : 0 ≤ a) (h2 : 0 ≤ b) : 0 ≤ a + b :=
  le_trans h (nonneg_comb h2 (by cring))
theorem mul_nonneg {a b : K} (h : 0 ≤ a) (h2 : 0 ≤ b) : 0 ≤ a * b := by
  rcases h with h | h
  · rcases h2 with h2 | h2
    · exact Or.inl (mul_pos _ _ h h2)
    · subst h2; right; cring
  · subst h; right; cring
theorem add_le_add {a b c d : K} (h : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  nonneg_comb (add_nonneg (sub_nonneg h) (sub_nonneg h2)) (by cring)
theorem add_lt_add {a b c d : K} (h : a < b) (h2 : c < d) : a + c < b + d :=
  pos_comb (add_pos (sub_pos h) (sub_pos h2)) (by cring)
theorem mul_le_mul_left {a b c : K} (h : a ≤ b) (h2 : 0 ≤ c) : c * a ≤ c * b :=
  nonneg_comb (mul_nonneg h2 (sub_nonneg h)) (by cring)
theorem mul_le_mul_right {a b c : K} (h : a ≤ b) (h2 : 0 ≤ c) : a * c ≤ b * c :=
  nonneg_comb (mul_nonneg h2 (sub_nonneg h)) (by cring)
theorem mul_lt_mul_left {a b c : K} (h : a < b) (h2 : 0 < c) : c * a < c * b :=
  pos_comb (mul_pos _ _ h2 (sub_pos h)) (by cring)
theorem mul_le_mul {a b c d : K} (h : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  le_trans (mul_le_mul_right h hc) (mul_le_mul_left h2 hb)

theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  rcases lt_total 0 a with h | h | h
  · exact Or.inl (mul_pos _ _ h h)
  · subst h; right; cring
  · have h2 : 0 < -a := by have := sub_pos h; rwa [zero_add] at this
    have := mul_pos _ _ h2 h2
    left; rwa [show -a * -a = a * a by cring] at this
theorem sq_pos {a : K} (h : a ≠ 0) : 0 < a * a := by
  rcases sq_nonneg a with h2 | h2
  · exact h2
  · exfalso; apply h
    have h3 : a * a * (a⁻¹ * a⁻¹) = 1 := by
      rw [show a * a * (a⁻¹ * a⁻¹) = (a * a⁻¹) * (a * a⁻¹) by cring, mul_inv a h, mul_one]
    rw [← h2, zero_mul] at h3
    exact absurd h3 zero_ne_one
theorem zero_lt_one : (0 : K) < 1 := by
  have := sq_pos (K := K) (a := 1) (fun h => zero_ne_one h.symm)
  rwa [mul_one] at this
theorem natCast_nonneg : ∀ n : Nat, (0 : K) ≤ natCast n
  | 0 => le_refl _
  | n + 1 => add_nonneg (natCast_nonneg n) (le_of_lt zero_lt_one)
theorem natCast_pos : ∀ n : Nat, 0 < n → (0 : K) < natCast n
  | n + 1, _ => add_pos_of_nonneg_of_pos (natCast_nonneg n) zero_lt_one
theorem cast_pos {z : Int} (h : 0 < z) : (0 : K) < (z : K) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt h)
  exact natCast_pos n (by omega)
theorem cast_nonneg {z : Int} (h : 0 ≤ z) : (0 : K) ≤ (z : K) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact natCast_nonneg n
theorem cast_le {a b : Int} (h : a ≤ b) : (a : K) ≤ (b : K) := by
  refine nonneg_comb (cast_nonneg (z := b - a) (by omega)) ?_
  rw [Int.sub_eq_add_neg, cast_add, cast_neg]
theorem cast_lt {a b : Int} (h : a < b) : (a : K) < (b : K) := by
  refine pos_comb (cast_pos (z := b - a) (by omega)) ?_
  rw [Int.sub_eq_add_neg, cast_add, cast_neg]
theorem cast_ne {a : Int} (h : a ≠ 0) : (a : K) ≠ 0 := by
  rcases Int.lt_or_gt_of_ne h with h | h
  · intro e
    have := cast_pos (K := K) (z := -a) (by omega)
    rw [cast_neg, e, neg_zero] at this
    exact lt_irrefl _ this
  · exact ne_of_gt (cast_pos h)

theorem inv_mul {a : K} (h : a ≠ 0) : a⁻¹ * a = 1 := by rw [mul_comm, mul_inv a h]
theorem inv_pos {a : K} (h : 0 < a) : 0 < a⁻¹ := by
  have ha := ne_of_gt h
  have hi : a⁻¹ ≠ 0 := fun e => by
    have := mul_inv a ha; rw [e, mul_zero] at this; exact zero_ne_one this
  have := mul_pos _ _ h (sq_pos hi)
  rwa [← mul_assoc, mul_inv a ha, one_mul] at this
theorem mul_ne_zero {a b : K} (h : a ≠ 0) (h2 : b ≠ 0) : a * b ≠ 0 := fun e => by
  have : a * b * (a⁻¹ * b⁻¹) = 1 := by
    rw [show a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) by cring, mul_inv a h, mul_inv b h2, mul_one]
  rw [e, zero_mul] at this; exact zero_ne_one this
theorem mul_cancel {a b c : K} (h : a ≠ 0) (e : a * b = a * c) : b = c := by
  have := congrArg (a⁻¹ * ·) e
  simpa only [← mul_assoc, inv_mul h, one_mul] using this
theorem inv_ne_zero {a : K} (h : a ≠ 0) : a⁻¹ ≠ 0 := fun e => by
  have := mul_inv a h; rw [e, mul_zero] at this; exact zero_ne_one this
theorem pow_pos {a : K} (h : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => zero_lt_one
  | n + 1 => mul_pos _ _ (pow_pos h n) h
theorem pow_le_one {a : K} (h : 0 < a) (h1 : a ≤ 1) : ∀ n : Nat, a ^ n ≤ 1
  | 0 => le_refl _
  | n + 1 => by
    have := mul_le_mul (pow_le_one h h1 n) h1 (le_of_lt h) (le_of_lt zero_lt_one)
    rwa [mul_one] at this
theorem pow_le_pow {a : K} (h : 0 < a) (h1 : a ≤ 1) {m n : Nat} (hm : m ≤ n) : a ^ n ≤ a ^ m := by
  have := mul_le_mul_left (pow_le_one h h1 (n - m)) (le_of_lt (pow_pos h m))
  rwa [← pow_add, mul_one, Nat.add_sub_cancel' hm] at this
theorem exists_min {a b : K} (ha : 0 < a) (hb : 0 < b) : ∃ c : K, 0 < c ∧ c ≤ a ∧ c ≤ b := by
  rcases le_total a b with h | h
  · exact ⟨a, ha, le_refl _, h⟩
  · exact ⟨b, hb, h, le_refl _⟩
end Order

/-! ## Complex numbers -/
namespace Cx
variable {K : Type} [OrderedField K]

@[simp] theorem zero_re : (0 : Cx K).re = 0 := rfl
@[simp] theorem zero_im : (0 : Cx K).im = 0 := rfl
@[simp] theorem one_re : (1 : Cx K).re = 1 := rfl
@[simp] theorem one_im : (1 : Cx K).im = 0 := rfl
@[simp] theorem add_re (a b : Cx K) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : Cx K) : (a + b).im = a.im + b.im := rfl
@[simp] theorem neg_re (a : Cx K) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : Cx K) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : Cx K) : (a * b).re = a.re * b.re + -(a.im * b.im) := rfl
@[simp] theorem mul_im (a b : Cx K) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem conj_re (a : Cx K) : (conj a).re = a.re := rfl
@[simp] theorem conj_im (a : Cx K) : (conj a).im = -a.im := rfl
@[simp] theorem ofReal_re (a : K) : (ofReal a).re = a := rfl
@[simp] theorem ofReal_im (a : K) : (ofReal a).im = 0 := rfl

/-- Compare real and imaginary parts. -/
macro "cx" : tactic => `(tactic| (apply Cx.ext <;> (try unfold normSq) <;> simp only [zero_re, zero_im, one_re, one_im, add_re, add_im,
  neg_re, neg_im, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im] <;> cring))

instance : CRing (Cx K) where
  add_assoc _ _ _ := by cx
  add_comm _ _ := by cx
  add_zero _ := by cx
  add_neg _ := by cx
  mul_assoc _ _ _ := by cx
  mul_comm _ _ := by cx
  mul_one _ := by cx
  mul_add _ _ _ := by cx

theorem conj_add (a b : Cx K) : conj (a + b) = conj a + conj b := by cx
theorem conj_mul (a b : Cx K) : conj (a * b) = conj a * conj b := by cx
theorem conj_neg (a : Cx K) : conj (-a) = -conj a := by cx
theorem conj_conj (a : Cx K) : conj (conj a) = a := by cx
theorem conj_zero : conj (0 : Cx K) = 0 := by cx
theorem conj_one : conj (1 : Cx K) = 1 := by cx
theorem conj_ofReal (a : K) : conj (ofReal a) = ofReal a := by cx
theorem conj_pow (a : Cx K) (n : Nat) : conj (a ^ n) = conj a ^ n := by
  induction n with
  | zero => exact conj_one
  | succ n ih => rw [pow_succ, conj_mul, ih, pow_succ]
theorem mul_conj (a : Cx K) : a * conj a = ofReal (normSq a) := by cx
theorem ofReal_add (a b : K) : ofReal (a + b) = ofReal a + ofReal b := by cx
theorem ofReal_mul (a b : K) : ofReal (a * b) = ofReal a * ofReal b := by cx
theorem ofReal_neg (a : K) : ofReal (-a) = -ofReal a := by cx
theorem ofReal_zero : ofReal (0 : K) = 0 := rfl
theorem ofReal_one : ofReal (1 : K) = 1 := rfl
theorem ofReal_pow (a : K) (n : Nat) : ofReal (a ^ n) = ofReal a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ofReal_mul, ih, pow_succ]
theorem natCast_eq (n : Nat) : (natCast n : Cx K) = ofReal (natCast n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natCast, ih, natCast, ofReal_add]; rfl
theorem ofReal_inj {a b : K} (h : ofReal a = ofReal b) : a = b := congrArg Cx.re h

theorem normSq_nonneg (a : Cx K) : 0 ≤ normSq a := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem normSq_pos {a : Cx K} (h : a ≠ 0) : 0 < normSq a := by
  by_cases h1 : a.re = 0
  · by_cases h2 : a.im = 0
    · exact absurd (Cx.ext h1 h2) h
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos h2)
  · exact add_pos_of_pos_of_nonneg (sq_pos h1) (sq_nonneg _)
theorem normSq_zero : normSq (0 : Cx K) = 0 := by unfold normSq; simp only [zero_re, zero_im]; cring
theorem eq_zero_of_normSq {a : Cx K} (h : normSq a = 0) : a = 0 := by
  apply Classical.byContradiction; intro h2
  have := normSq_pos h2; rw [h] at this; exact OrderedField.lt_irrefl _ this
theorem normSq_mul (a b : Cx K) : normSq (a * b) = normSq a * normSq b := by
  unfold normSq; simp only [mul_re, mul_im]; cring
theorem normSq_conj (a : Cx K) : normSq (conj a) = normSq a := by
  unfold normSq; simp only [conj_re, conj_im]; cring
theorem normSq_neg (a : Cx K) : normSq (-a) = normSq a := by
  unfold normSq; simp only [neg_re, neg_im]; cring
theorem normSq_ofReal (a : K) : normSq (ofReal a) = a * a := by
  unfold normSq; simp only [ofReal_re, ofReal_im]; cring
theorem normSq_add_le (a b : Cx K) : normSq (a + b) ≤ ((2 : Int) : K) * normSq a + ((2 : Int) : K) * normSq b := by
  refine nonneg_comb (normSq_nonneg (a + -b)) ?_
  unfold normSq; simp only [add_re, add_im, neg_re, neg_im]; cring

theorem mul_ne_zero {a b : Cx K} (h : a ≠ 0) (h2 : b ≠ 0) : a * b ≠ 0 := fun e => by
  have := STliFT.mul_ne_zero (ne_of_gt (normSq_pos h)) (ne_of_gt (normSq_pos h2))
  rw [← normSq_mul, e, normSq_zero] at this; exact this rfl
theorem mul_cancel {a b c : Cx K} (h : a ≠ 0) (e : a * b = a * c) : b = c := by
  apply Classical.byContradiction; intro h2
  have h3 : b + -c ≠ 0 := fun h4 => h2 (comb h4 (by cring))
  exact mul_ne_zero h h3 (comb e (by cring))
end Cx
open Cx

/-! ## Finite sums -/
section Sum
variable {R : Type} [CRing R]

theorem sum_zero (f : Nat → R) : sum 0 f = 0 := rfl
theorem sum_succ (n : Nat) (f : Nat → R) : sum (n + 1) f = sum n f + f n := rfl
theorem sum_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ, sum_succ, ih fun i hi => h i (by omega), h n (by omega)]
theorem sum_eq_zero {n : Nat} {f : Nat → R} (h : ∀ i, i < n → f i = 0) : sum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ, ih fun i hi => h i (by omega), h n (by omega), add_zero]
theorem sum_add (n : Nat) (f g : Nat → R) : sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih => rw [sum_succ, ih, sum_succ, sum_succ]; cring
theorem sum_neg (n : Nat) (f : Nat → R) : sum n (fun i => -f i) = -sum n f := by
  induction n with
  | zero => exact neg_zero.symm
  | succ n ih => rw [sum_succ, ih, sum_succ]; cring
theorem sum_mul_left (n : Nat) (c : R) (f : Nat → R) : sum n (fun i => c * f i) = c * sum n f := by
  induction n with
  | zero => exact (mul_zero _).symm
  | succ n ih => rw [sum_succ, ih, sum_succ]; cring
theorem sum_mul_right (n : Nat) (c : R) (f : Nat → R) : sum n (fun i => f i * c) = sum n f * c := by
  induction n with
  | zero => exact (zero_mul _).symm
  | succ n ih => rw [sum_succ, ih, sum_succ]; cring
theorem sum_comm (m n : Nat) (f : Nat → Nat → R) :
    sum m (fun i => sum n fun j => f i j) = sum n fun j => sum m fun i => f i j := by
  induction m with
  | zero => exact (sum_eq_zero fun _ _ => rfl).symm
  | succ m ih => rw [sum_succ, ih, ← sum_add]; rfl
theorem sum_single {n : Nat} {f : Nat → R} {a : Nat} (ha : a < n)
    (h : ∀ i, i < n → i ≠ a → f i = 0) : sum n f = f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_succ]
    by_cases h1 : a = n
    · subst h1; rw [sum_eq_zero fun i hi => h i (by omega) (by omega), zero_add]
    · rw [ih (by omega) fun i hi => h i (by omega), h n (by omega) (by omega), add_zero]
theorem sum_split (m n : Nat) (f : Nat → R) :
    sum (m + n) f = sum m f + sum n fun i => f (m + i) := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih => rw [← Nat.add_assoc, sum_succ, ih, sum_succ, add_assoc]
theorem sum_const (n : Nat) (c : R) : sum n (fun _ => c) = natCast n * c := by
  induction n with
  | zero => exact (zero_mul _).symm
  | succ n ih => rw [sum_succ, ih, natCast]; cring
theorem sum_cast (n : Nat) (f : Nat → Int) : (sum n fun i => ((f i : Int) : R)) = ((sum n f : Int) : R) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ, ih]; exact (cast_add _ _).symm
/-- A square sum is its diagonal plus, for each lag `d + 1`, the two off-diagonals. -/
theorem sum_lags (n : Nat) (f : Nat → Nat → R) :
    (sum n fun i => sum n fun j => f i j) =
      sum n fun d => sum (n - d) fun i => if d = 0 then f i i else f i (i + d) + f (i + d) i := by
  have key : ∀ n, (sum n fun d => (if d = 0 then f n n else f (n - d) n + f n (n - d))) + (if n = 0 then f n n else f 0 n + f n 0)
      = sum n (fun i => f i n) + sum n (fun j => f n j) + f n n := by
    intro n
    have rev : ∀ (n : Nat) (g : Nat → R), sum n (fun d => g (n - d)) + g 0 = sum n g + g n := by
      intro n g
      have : ∀ k, k ≤ n → sum k (fun d => g (n - d)) + sum (n - k + 1) g = sum n g + g n := by
        intro k
        induction k with
        | zero => intro _; rw [Nat.sub_zero, sum_zero, zero_add]; rfl
        | succ k ih =>
          intro hk
          have := ih (by omega)
          rw [← this, sum_succ, show n - k + 1 = (n - (k + 1) + 1) + 1 by omega, sum_succ (n - (k + 1) + 1),
            show n - (k + 1) + 1 = n - k by omega]
          cring
      have h := this n (Nat.le_refl n)
      rw [Nat.sub_self, sum_succ, sum_zero, zero_add] at h
      exact h
    cases n with
    | zero => simp only [sum_zero, if_pos]; cring
    | succ n =>
      have h := rev (n + 1) (fun i => if i = n + 1 then f (n + 1) (n + 1) else f i (n + 1) + f (n + 1) i)
      simp only [if_pos] at h
      rw [← sum_add, show sum (n + 1) (fun i => f i (n + 1) + f (n + 1) i) =
        sum (n + 1) (fun i => if i = n + 1 then f (n + 1) (n + 1) else f i (n + 1) + f (n + 1) i) from
          sum_congr fun i hi => by rw [if_neg (by omega)], ← h, if_neg (by omega), if_neg (by omega)]
      congr 1
      apply sum_congr; intro d hd
      by_cases h0 : d = 0
      · subst h0; simp
      · rw [if_neg h0, if_neg (by omega)]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_succ, show (sum n fun i => sum (n + 1) fun j => f i j) = (sum n fun i => sum n fun j => f i j) + sum n fun i => f i n by
      rw [← sum_add]; rfl, ih]
    conv => rhs; rw [sum_succ]
    rw [show sum n (fun d => sum (n + 1 - d) fun i => if d = 0 then f i i else f i (i + d) + f (i + d) i) =
      sum n (fun d => (sum (n - d) fun i => if d = 0 then f i i else f i (i + d) + f (i + d) i) + (if d = 0 then f n n else f (n - d) n + f n (n - d))) from
        sum_congr fun d hd => by
          rw [show n + 1 - d = (n - d) + 1 by omega, sum_succ]
          by_cases h0 : d = 0
          · subst h0; simp
          · rw [if_neg h0, if_neg h0, show n - d + d = n by omega], sum_add]
    have s1 : ∀ g : Nat → R, sum (0 + 1) g = g 0 := fun g => by rw [sum_succ, sum_zero, zero_add]
    rw [show n + 1 - n = 0 + 1 by omega, s1, Nat.zero_add]
    rw [sum_succ, add_assoc]
    have := key n
    rw [show (if n = 0 then f 0 0 else f 0 n + f n 0) = if n = 0 then f n n else f 0 n + f n 0 by
      split
      · rename_i h; subst h; rfl
      · rfl]
    exact comb this.symm (by cring)
end Sum

section SumK
variable {K : Type} [OrderedField K]

theorem sum_nonneg {n : Nat} {f : Nat → K} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sum n f := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact add_nonneg (ih fun i hi => h i (by omega)) (h n (by omega))
theorem sum_le_sum {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))
theorem sum_pos {n : Nat} {f : Nat → K} (h : ∀ i, i < n → 0 ≤ f i) {a : Nat} (ha : a < n)
    (hp : 0 < f a) : 0 < sum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h1 : a = n
    · subst h1; exact add_pos_of_nonneg_of_pos (sum_nonneg fun i hi => h i (by omega)) hp
    · exact add_pos_of_pos_of_nonneg (ih (fun i hi => h i (by omega)) (by omega)) (h n (by omega))
theorem le_sum {n : Nat} {f : Nat → K} (h : ∀ i, i < n → 0 ≤ f i) {a : Nat} (ha : a < n) : f a ≤ sum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h1 : a = n
    · subst h1; exact nonneg_comb (sum_nonneg (n := a) (f := f) fun i hi => h i (by omega)) (by rw [sum_succ]; cring)
    · exact le_trans (ih (fun i hi => h i (by omega)) (by omega)) (nonneg_comb (h n (by omega)) (by rw [sum_succ]; cring))
theorem sum_re (n : Nat) (f : Nat → Cx K) : (sum n f).re = sum n fun i => (f i).re := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ, add_re, ih]; rfl
theorem sum_conj (n : Nat) (f : Nat → Cx K) : conj (sum n f) = sum n fun i => conj (f i) := by
  induction n with
  | zero => exact conj_zero
  | succ n ih => rw [sum_succ, conj_add, ih]; rfl
theorem sum_ofReal (n : Nat) (f : Nat → K) : ofReal (sum n f) = sum n fun i => ofReal (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ, ofReal_add, ih]; rfl
end SumK
end STliFT

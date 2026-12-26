import STliFT.Base
/-!
# Orders of magnitude as `t → 0`

`IsO k f` says `|f t| ≤ C tᵏ` for `0 < t ≤ 1/2`. A finite family of corrections of positive order
preserves positive definiteness and changes the trace arbitrarily little for all small `t`.
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

/-- `0 < t ≤ 1/2`. -/
def Small (t : K) : Prop := 0 < t ∧ ((2 : Int) : K) * t ≤ 1

theorem Small.le_one {t : K} (h : Small t) : t ≤ 1 := by
  refine le_trans (nonneg_comb (le_of_lt h.1) ?_) h.2
  rw [show ((2 : Int) : K) = 1 + 1 by cring]; cring

/-- `|f t|² ≤ C t^(2k)` for some constant and all `0 < t ≤ 1/2`. -/
def IsO (k : Nat) (f : K → Cx K) : Prop :=
  ∃ C : K, 0 ≤ C ∧ ∀ t, Small t → normSq (f t) ≤ C * (t ^ k * t ^ k)

theorem pow_sq_pos {t : K} (h : 0 < t) (k : Nat) : 0 < t ^ k * t ^ k := mul_pos _ _ (pow_pos h k) (pow_pos h k)

theorem IsO.zero (k : Nat) : IsO (K := K) k fun _ => 0 :=
  ⟨0, le_refl _, fun t _ => by rw [normSq_zero, zero_mul]; exact le_refl _⟩

theorem IsO.congr {k : Nat} {f g : K → Cx K} (h : IsO k f) (e : ∀ t, Small t → g t = f t) : IsO k g := by
  obtain ⟨C, h0, h1⟩ := h
  exact ⟨C, h0, fun t ht => by rw [e t ht]; exact h1 t ht⟩

theorem IsO.add {k : Nat} {f g : K → Cx K} (h : IsO k f) (h2 : IsO k g) : IsO k fun t => f t + g t := by
  obtain ⟨C, c0, c1⟩ := h
  obtain ⟨D, d0, d1⟩ := h2
  have two : (0 : K) ≤ ((2 : Int) : K) := cast_nonneg (by decide)
  refine ⟨((2 : Int) : K) * C + ((2 : Int) : K) * D, add_nonneg (mul_nonneg two c0) (mul_nonneg two d0), fun t ht => ?_⟩
  refine le_trans (normSq_add_le _ _) ?_
  exact nonneg_comb (add_nonneg (mul_nonneg two (sub_nonneg (c1 t ht))) (mul_nonneg two (sub_nonneg (d1 t ht)))) (by cring)

theorem IsO.neg {k : Nat} {f : K → Cx K} (h : IsO k f) : IsO k fun t => -f t := by
  obtain ⟨C, c0, c1⟩ := h
  exact ⟨C, c0, fun t ht => by rw [normSq_neg]; exact c1 t ht⟩

theorem IsO.sum {k n : Nat} {f : Nat → K → Cx K} (h : ∀ i, i < n → IsO k (f i)) :
    IsO k fun t => sum n fun i => f i t := by
  induction n with
  | zero => exact IsO.zero k
  | succ n ih => exact (ih fun i hi => h i (by omega)).add (h n (by omega))

theorem IsO.weaken {k l : Nat} {f : K → Cx K} (h : IsO k f) (hl : l ≤ k) : IsO l f := by
  obtain ⟨C, c0, c1⟩ := h
  refine ⟨C, c0, fun t ht => le_trans (c1 t ht) (mul_le_mul_left ?_ c0)⟩
  have := pow_le_pow ht.1 ht.le_one hl
  exact mul_le_mul this this (le_of_lt (pow_pos ht.1 _)) (le_of_lt (pow_pos ht.1 _))

/-- Multiplication by a power of `t`. -/
theorem IsO.pow_mul {k : Nat} {f : K → Cx K} (m : Nat) (h : IsO k f) :
    IsO (m + k) fun t => ofReal (t ^ m) * f t := by
  obtain ⟨C, c0, c1⟩ := h
  refine ⟨C, c0, fun t ht => ?_⟩
  rw [normSq_mul, normSq_ofReal, pow_add]
  have := mul_le_mul_left (c1 t ht) (le_of_lt (pow_sq_pos ht.1 m))
  exact le_trans this (le_of_eq (by cring))

/-- Division by a power of `t`. -/
theorem IsO.div {k : Nat} {f : K → Cx K} (m : Nat) (h : IsO (m + k) f) :
    IsO k fun t => ofReal (t ^ m)⁻¹ * f t := by
  obtain ⟨C, c0, c1⟩ := h
  refine ⟨C, c0, fun t ht => ?_⟩
  rw [normSq_mul, normSq_ofReal]
  have hp := pow_pos ht.1 m
  have hi := inv_pos hp
  have := mul_le_mul_left (c1 t ht) (le_of_lt (mul_pos _ _ hi hi))
  refine le_trans this (le_of_eq ?_)
  rw [pow_add]
  have e := inv_mul (ne_of_gt hp)
  generalize (t ^ m)⁻¹ = a at *
  rw [show a * a * (C * (t ^ m * t ^ k * (t ^ m * t ^ k))) = C * ((a * t ^ m) * (a * t ^ m)) * (t ^ k * t ^ k) by cring, e]
  cring

theorem IsO.const (c : Cx K) : IsO 0 fun _ => c :=
  ⟨normSq c, normSq_nonneg c, fun t _ => by rw [pow_zero, mul_one, mul_one]; exact le_refl _⟩

/-- Multiplication by a factor bounded by 2. -/
theorem IsO.bounded {k : Nat} {f : K → Cx K} {g : K → K} (h : IsO k f)
    (hg : ∀ t, Small t → 0 ≤ g t ∧ g t ≤ ((2 : Int) : K)) : IsO k fun t => ofReal (g t) * f t := by
  obtain ⟨C, c0, c1⟩ := h
  have two : (0 : K) ≤ ((2 : Int) : K) := cast_nonneg (by decide)
  refine ⟨((2 : Int) : K) * ((2 : Int) : K) * C, mul_nonneg (mul_nonneg two two) c0, fun t ht => ?_⟩
  rw [normSq_mul, normSq_ofReal]
  obtain ⟨g0, g1⟩ := hg t ht
  have := mul_le_mul (mul_le_mul g1 g1 g0 two) (c1 t ht) (normSq_nonneg _) (mul_nonneg two two)
  exact le_trans this (le_of_eq (by cring))

theorem IsO.conj {k : Nat} {f : K → Cx K} (h : IsO k f) : IsO k fun t => conj (f t) := by
  obtain ⟨C, c0, c1⟩ := h
  exact ⟨C, c0, fun t ht => by rw [normSq_conj]; exact c1 t ht⟩

theorem IsO.re {k : Nat} {f : K → Cx K} (h : IsO k f) : IsO k fun t => ofReal (f t).re := by
  obtain ⟨C, c0, c1⟩ := h
  refine ⟨C, c0, fun t ht => le_trans ?_ (c1 t ht)⟩
  rw [normSq_ofReal]; exact nonneg_comb (sq_nonneg (f t).im) (by unfold normSq; cring)

theorem uniform {k n : Nat} {f : Nat → K → Cx K} (h : ∀ i, i < n → IsO k (f i)) :
    ∃ C : K, 0 ≤ C ∧ ∀ i, i < n → ∀ t, Small t → normSq (f i t) ≤ C * (t ^ k * t ^ k) := by
  induction n with
  | zero => exact ⟨0, le_refl _, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨C, c0, c1⟩ := ih fun i hi => h i (by omega)
    obtain ⟨D, d0, d1⟩ := h n (by omega)
    refine ⟨C + D, add_nonneg c0 d0, fun i hi t ht => ?_⟩
    have hp := le_of_lt (pow_sq_pos ht.1 k)
    by_cases e : i = n
    · subst e; exact le_trans (d1 t ht) (mul_le_mul_right (nonneg_comb c0 (by cring)) hp)
    · exact le_trans (c1 i (by omega) t ht) (mul_le_mul_right (nonneg_comb d0 (by cring)) hp)

theorem uniform2 {k n m : Nat} {f : Nat → Nat → K → Cx K} (h : ∀ i, i < n → ∀ j, j < m → IsO k (f i j)) :
    ∃ C : K, 0 ≤ C ∧ ∀ i, i < n → ∀ j, j < m → ∀ t, Small t → normSq (f i j t) ≤ C * (t ^ k * t ^ k) := by
  induction n with
  | zero => exact ⟨0, le_refl _, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨C, c0, c1⟩ := ih fun i hi => h i (by omega)
    obtain ⟨D, d0, d1⟩ := uniform (h n (by omega))
    refine ⟨C + D, add_nonneg c0 d0, fun i hi j hj t ht => ?_⟩
    have hp := le_of_lt (pow_sq_pos ht.1 k)
    by_cases e : i = n
    · subst e; exact le_trans (d1 j hj t ht) (mul_le_mul_right (nonneg_comb c0 (by cring)) hp)
    · exact le_trans (c1 i (by omega) j hj t ht) (mul_le_mul_right (nonneg_comb d0 (by cring)) hp)

/-- A matrix with entries of modulus at most `l` has form at least `-l N |v|²`. -/
theorem form_small {N : Nat} {D : Nat → Nat → Cx K} {l : K} (hl : 0 < l)
    (hD : ∀ i, i < N → ∀ j, j < N → normSq (D i j) ≤ l * l) (v : Nat → Cx K) :
    -(l * natCast N * energy N v) ≤ form N D v := by
  have term : ∀ i, i < N → ∀ j, j < N → 0 ≤ ((2 : Int) : K) * (conj (v i) * D i j * v j).re +
      l * (normSq (v i) + normSq (v j)) := by
    intro i hi j hj
    have h1 := normSq_nonneg (ofReal l * v i + D i j * v j)
    have h2 := mul_le_mul_right (hD i hi j hj) (normSq_nonneg (v j))
    have h3 := mul_nonneg (le_of_lt (inv_pos hl)) (add_nonneg h1 (sub_nonneg h2))
    have e := inv_mul (ne_of_gt hl)
    refine le_trans h3 (le_of_eq ?_)
    unfold normSq
    simp only [mul_re, mul_im, add_re, add_im, conj_re, conj_im, ofReal_re, ofReal_im]
    exact comb_mul (((2 : Int) : K) * (((v i).re * (D i j).re + (v i).im * (D i j).im) * (v j).re +
      -(((v i).re * (D i j).im + -((v i).im * (D i j).re)) * (v j).im)) +
      l * ((v i).re * (v i).re + (v i).im * (v i).im + ((v j).re * (v j).re + (v j).im * (v j).im))) e (by cring)
  have total := sum_nonneg fun i hi => sum_nonneg fun j hj => term i hi j hj
  have rows : (sum N fun i => sum N fun j => l * (normSq (v i) + normSq (v j))) =
      ((2 : Int) : K) * (l * natCast N * energy N v) := by
    rw [sum_congr fun i _ => by rw [sum_mul_left, sum_add, sum_const], sum_mul_left, sum_add, sum_const, sum_mul_left]
    unfold energy; cring
  rw [sum_congr fun i _ => by rw [sum_add, sum_mul_left], sum_add, sum_mul_left, rows,
    show (sum N fun i => sum N fun j => (conj (v i) * D i j * v j).re) = form N D v by
      unfold form; rw [sum_re]; exact sum_congr fun i _ => (sum_re _ _).symm] at total
  have two : (0 : K) < ((2 : Int) : K) := cast_pos (by decide)
  have h4 := mul_nonneg (le_of_lt (inv_pos two)) total
  refine nonneg_comb h4 ?_
  exact comb_mul (-(form N D v + l * natCast N * energy N v)) (inv_mul (ne_of_gt two)) (by cring)

theorem trace_small {N : Nat} {D : Nat → Nat → Cx K} {l : K} (hl : 0 < l)
    (hD : ∀ i, i < N → ∀ j, j < N → normSq (D i j) ≤ l * l) : trace N D ≤ l * natCast N := by
  rw [mul_comm, ← sum_const]
  apply sum_le_sum; intro i hi
  rcases le_total (D i i).re l with h | h
  · exact h
  · right
    have h1 := hD i hi i hi
    have h2 : (D i i).re * (D i i).re ≤ l * l :=
      le_trans (nonneg_comb (sq_nonneg (D i i).im) (by unfold normSq; cring)) h1
    apply le_antisymm _ h
    rcases h with h | h
    · exfalso
      have h3 := mul_pos _ _ (sub_pos h) (add_pos (lt_trans _ _ _ hl h) hl)
      exact not_lt_of_le h2 (pos_comb h3 (by cring))
    · exact le_of_eq h.symm

/-- Corrections of positive order are harmless for all small `t`. -/
theorem perturb {N : Nat} {Y : Nat → Nat → Cx K} {D : K → Nat → Nat → Cx K} {μ ε : K}
    (hμ : 0 < μ) (hm : ∀ v, μ * energy N v ≤ form N Y v)
    (hD : ∀ i, i < N → ∀ j, j < N → IsO 1 fun t => D t i j) (hε : 0 < ε) :
    ∃ δ : K, 0 < δ ∧ ∀ t, 0 < t → t < δ → Small t ∧
      (∃ ν : K, 0 < ν ∧ ∀ v, ν * energy N v ≤ form N (fun i j => Y i j + D t i j) v) ∧
      trace N (fun i j => Y i j + D t i j) < trace N Y + ε := by
  obtain ⟨C, c0, c1⟩ := uniform2 hD
  -- `l` with `l N < μ`, `l N < ε`
  obtain ⟨η, e0, e1, e2⟩ := exists_min hμ hε
  obtain ⟨l, l0, _, _, l3⟩ := exists_small e0 (natCast_nonneg N)
  obtain ⟨δ, d0, d1, d2, d3⟩ := exists_small (mul_pos _ _ l0 l0) c0
  refine ⟨δ, d0, fun t ht htd => ?_⟩
  have hs : Small t := ⟨ht, le_trans (mul_le_mul_left (le_of_lt htd) (cast_nonneg (by decide))) d2⟩
  have small : ∀ i, i < N → ∀ j, j < N → normSq (D t i j) ≤ l * l := by
    intro i hi j hj
    refine le_trans (c1 i hi j hj t hs) (le_trans ?_ (le_of_lt d3))
    rw [mul_comm δ, pow_succ, pow_zero, one_mul]
    refine mul_le_mul_left (le_trans ?_ (le_of_lt htd)) c0
    have := mul_le_mul_left hs.le_one (le_of_lt ht)
    rwa [mul_one] at this
  refine ⟨hs, ?_, ?_⟩
  · refine ⟨_, sub_pos (lt_of_lt_of_le l3 e1), fun v => ?_⟩
    rw [form_add]
    exact nonneg_comb (add_nonneg (sub_nonneg (hm v)) (sub_nonneg (form_small l0 small v))) (by cring)
  · have : trace N (fun i j => Y i j + D t i j) = trace N Y + trace N (D t) := by
      unfold trace; rw [← sum_add]; rfl
    rw [this]
    exact add_lt_add_left _ _ _ (lt_of_le_of_lt (trace_small l0 small) (lt_of_lt_of_le l3 e2))

end STliFT

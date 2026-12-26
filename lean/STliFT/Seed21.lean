import STliFT.Window21
/-!
# Section 2: the sparse example at length 21

`seed` is the vector `u` with the five amplitudes `t², t, 1, t, t²`, `t = 1/10`, at the indices
0, 4, 8, 12, 16. `block` is the block diagonal matrix `D`. Every `z` at a distance below `10⁻⁶`
from `u` gives a positive definite matrix `D + z z* - u u*` with the data of `z`.
-/
namespace STliFT
open CRing Cx OrderedField

/-- `100 u`. -/
def seedInt (i : Nat) : Int :=
  if i = 0 then 1 else if i = 4 then 10 else if i = 8 then 100 else if i = 12 then 10 else if i = 16 then 1 else 0

/-- `50000 D`. -/
def blockInt (i j : Nat) : Int :=
  if i = j then
    if i = 0 then 5 else if i ≤ 5 then 100 else if i ≤ 10 then 10000 else if i ≤ 15 then 100 else 1
  else if i + 4 = j ∨ j + 4 = i then
    if min i j = 1 then 50 else if min i j = 6 then 4950 else if min i j = 11 then 50 else 0
  else 0

section
variable (K : Type) [OrderedField K]
/-- The vector `u`. -/
def seed : Nat → Cx K := fun i => ofReal ((seedInt i : K) * ((100 : Int) : K)⁻¹)
/-- The matrix `D`. -/
def block : Nat → Nat → Cx K := fun i j => ofReal ((blockInt i j : K) * ((50000 : Int) : K)⁻¹)
end

theorem seed_sums : ∀ r, r < 6 → ∀ d, d < 10 →
    (sum (21 - d) fun i => if active r i && active r (i + d) then
      blockInt i (i + d) - 5 * (seedInt i * seedInt (i + d)) else 0) = 0 := by decide +kernel
theorem block_comm (i j : Nat) : blockInt i j = blockInt j i := by
  unfold blockInt
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), Nat.min_comm]
    by_cases h1 : i + 4 = j ∨ j + 4 = i
    · rw [if_pos h1, if_pos h1.symm]
    · rw [if_neg h1, if_neg (fun h => h1 h.symm)]
theorem block_dominant : ∀ i, i < 21 → excess 21 (fun i j => blockInt i j - if i = j then 1 else 0) i ≤ 0 := by
  decide +kernel

section
variable {K : Type} [OrderedField K]

theorem block_hermitian : Hermitian 21 (block K) := by
  intro i j _ _; unfold block; rw [conj_ofReal, block_comm]

/-- The least eigenvalue of `D` is at least `1/50000`. -/
theorem block_margin (v : Nat → Cx K) : ((50000 : Int) : K)⁻¹ * energy 21 v ≤ form 21 (block K) v := by
  have h := dominant_nonneg (K := K) (E := fun i j => blockInt i j - if i = j then 1 else 0)
    (fun i _ j _ => by
      show blockInt i j - _ = blockInt j i - _
      rw [block_comm i j]
      by_cases h : i = j
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]) block_dominant v
  have h1 := mul_nonneg (le_of_lt (inv_pos (cast_pos (K := K) (z := 50000) (by decide)))) h
  refine le_trans (nonneg_comb h1 ?_) (le_refl _)
  have e : energy 21 v = form 21 (diag fun _ => (1 : K)) v := by
    rw [form_diag]; exact sum_congr fun i _ => (one_mul _).symm
  rw [e, ← form_scale, ← form_scale, ← form_neg, ← form_add]
  apply form_congr; intro i j _ _
  unfold block diag
  rw [Int.sub_eq_add_neg, cast_add, cast_neg, ofReal_add, ofReal_neg, ofReal_mul]
  by_cases h : i = j
  · simp only [if_pos h]; rw [cast_one]; cring
  · simp only [if_neg h]; rw [cast_zero, ofReal_zero]; cring

theorem inv_product {a b c : Int} (ha : a ≠ 0) (hb : b ≠ 0) (h : c = a * b) : (c : K)⁻¹ = (a : K)⁻¹ * (b : K)⁻¹ := by
  have hc : c ≠ 0 := by subst h; exact Int.mul_ne_zero ha hb
  apply STliFT.mul_cancel (cast_ne (K := K) hc)
  rw [mul_inv _ (cast_ne hc), h, cast_mul,
    show (a : K) * b * ((a : K)⁻¹ * (b : K)⁻¹) = ((a : K) * (a : K)⁻¹) * ((b : K) * (b : K)⁻¹) by cring,
    mul_inv _ (cast_ne ha), mul_inv _ (cast_ne hb), one_mul]

theorem seed_outer (i j : Nat) : outer (seed K) i j = ofReal (((5 * (seedInt i * seedInt j) : Int) : K) * ((50000 : Int) : K)⁻¹) := by
  unfold outer seed
  rw [conj_ofReal, ← ofReal_mul, inv_product (a := 5) (b := 10000) (c := 50000) (by decide) (by decide) (by decide),
    inv_product (a := 100) (b := 100) (c := 10000) (by decide) (by decide) (by decide), cast_mul, cast_mul]
  congr 1
  have h5 := mul_inv ((5 : Int) : K) (cast_ne (by decide))
  generalize ((5 : Int) : K)⁻¹ = a at *
  generalize ((5 : Int) : K) = b at *
  exact comb_mul (-((seedInt i : K) * seedInt j * (((100 : Int) : K)⁻¹ * ((100 : Int) : K)⁻¹))) h5 (by cring)

/-- `D + z z* - u u*` with `z = u + h`, transported to the window with taps `s` and 1. -/
def seedMatrix (s : Int) (h : Nat → Cx K) : Nat → Nat → Cx K := scaledMatrix s (shifted (block K) (seed K) h)

theorem seed_difference (r d : Nat) (hr : r < 6) (hd : d < 10) :
    (sum (21 - d) fun i => if active r i && active r (i + d) then block K i (i + d) + -outer (seed K) i (i + d) else 0) = 0 := by
  have := congrArg (fun z : Int => ofReal ((z : K) * ((50000 : Int) : K)⁻¹)) (seed_sums r hr d hd)
  dsimp only at this
  rw [← sum_cast, ← sum_mul_right, sum_ofReal, cast_zero, zero_mul, ofReal_zero] at this
  refine Eq.trans (sum_congr fun i _ => ?_) this
  rw [seed_outer]; unfold block
  split
  · rw [Int.sub_eq_add_neg, cast_add, cast_neg, ← ofReal_neg, ← ofReal_add]; congr 1; cring
  · rw [cast_zero, zero_mul]; rfl

theorem seed_autocorr {s : Int} (hs : 0 < s) (h : Nat → Cx K) (r d : Nat) (hr : r < 6) (hd : d < 10) :
    autocorr shape21 (window21 s) (seedMatrix s h) r d =
      autocorr shape21 (window21 s) (outer (scaledSignal s fun i => seed K i + h i)) r d := by
  refine autocorr_eq_of_sums hs (E := fun i j => block K i j + -outer (seed K) i j) (fun i j => ?_) r d (seed_difference r d hr hd)
  unfold shifted; cring

theorem check_seed_energy : (sum 21 fun i => 5 * (seedInt i * seedInt i)) = 51010 := by decide

theorem seed_energy : energy 21 (seed K) = ((51010 : Int) : K) * ((50000 : Int) : K)⁻¹ := by
  rw [← trace_outer, ← check_seed_energy, ← sum_cast, ← sum_mul_right]
  exact sum_congr fun i _ => by rw [seed_outer, ofReal_re]

theorem seed_posDef_unscaled {h : Nat → Cx K} (hh : energy 21 h < ((1000000000000 : Int) : K)⁻¹) :
    PosDef 21 (shifted (block K) (seed K) h) := by
  refine shifted_posDef block_hermitian block_margin (e := ((2 : Int) : K)) ?_ (le_of_lt hh)
    (inv_pos (cast_pos (z := 1000000) (by decide))) (small_sum (by decide) (by decide) (by decide) (by decide))
  rw [seed_energy]
  have h5 := mul_inv ((50000 : Int) : K) (cast_ne (by decide))
  have := mul_le_mul_right (cast_le (K := K) (a := 51010) (b := 2 * 50000) (by decide)) (le_of_lt (inv_pos (cast_pos (K := K) (z := 50000) (by decide))))
  rwa [cast_mul 2 50000, mul_assoc, h5, mul_one] at this

theorem scaled_posDef {s : Int} (hs : 0 < s) {M : Nat → Nat → Cx K} (h : PosDef 21 M) : PosDef 21 (scaledMatrix s M) := by
  refine ⟨scaled_hermitian h.1, fun v ⟨i, hi, hv⟩ => ?_⟩
  rw [form_scaled]
  refine h.2 _ ⟨i, hi, Cx.mul_ne_zero (fun e => ?_) hv⟩
  exact ne_of_gt (inv_pos (cast_pos (K := K) (scale_pos hs i))) (ofReal_inj e)

theorem check_seed_trace : (sum 21 fun i => (5 * (seedInt i * seedInt i) - blockInt i i) * (if i % 5 = 0 then 1 else 4)) = 30603 := by decide

/-- The trace saving of Section 2 is `30603/200000`, for every `z`. -/
theorem seed_gap (h : Nat → Cx K) :
    energy 21 (scaledSignal 2 fun i => seed K i + h i) = trace 21 (seedMatrix (K := K) 2 h) +
      ((30603 : Int) : K) * ((200000 : Int) : K)⁻¹ := by
  rw [← trace_outer, outer_scaled]
  have key : trace 21 (scaledMatrix 2 (outer fun i => seed K i + h i)) + -trace 21 (seedMatrix (K := K) 2 h) =
      ((30603 : Int) : K) * ((200000 : Int) : K)⁻¹ := by
    unfold trace; rw [← sum_neg, ← sum_add, ← check_seed_trace, ← sum_cast, ← sum_mul_right]
    apply sum_congr; intro i _
    unfold seedMatrix scaledMatrix shifted
    have e : ((scale 2 i : Int) : K)⁻¹ * ((scale 2 i : Int) : K)⁻¹ = ((if i % 5 = 0 then 1 else 4 : Int) : K) * ((4 : Int) : K)⁻¹ := by
      unfold scale; split
      · rw [cast_one, one_mul, ← inv_product (a := 2) (b := 2) (c := 4) (by decide) (by decide) (by decide)]
      · have e1 := mul_inv ((1 : Int) : K) (cast_ne (by decide))
        rw [cast_one, one_mul] at e1
        rw [cast_one, e1, mul_inv _ (cast_ne (by decide)), one_mul]
    rw [inv_product (a := 50000) (b := 4) (c := 200000) (by decide) (by decide) (by decide), cast_mul,
      show ∀ a b c d : K, a * b * (c * d) = a * c * (b * d) from fun a b c d => by cring, ← e, Int.sub_eq_add_neg, cast_add, cast_neg]
    have s1 := congrArg Cx.re (seed_outer (K := K) i i)
    rw [ofReal_re] at s1
    generalize outer (fun k => seed K k + h k) i i = z at *
    generalize outer (seed K) i i = y at *
    unfold block
    simp only [mul_re, mul_im, ofReal_re, ofReal_im]
    show _ + -((_ * (_ + (_ + -_)) + -_) * _ + -_) = _
    rw [s1]; simp only [ofReal_re]; cring
  exact comb key (by cring)

end
end STliFT

import STliFT.Window21
import STliFT.Data
/-!
# Section 3: a trace gap at length 21

For taps 1 and 2 the signal `signal 2` has energy 645, and the positive definite matrix
`competitor 2` has trace 627 and the same intensities. For taps all 1 (`s = 1`) energy and trace
are both 741. Both statements hold in a ball of radius 1/500 around the signal, with the same
difference.
-/
namespace STliFT
open CRing Cx OrderedField

section
variable (K : Type) [OrderedField K]

/-- The signal `x = F⁻¹ z` of Section 3. -/
def signal (s : Int) : Nat → Cx K := fun i => ofReal ((scale s i : K)⁻¹ * (zAt i : K))

/-- The matrix `Y = F⁻¹ (z zᵀ + H) F⁻¹` of Section 3. -/
def competitor (s : Int) : Nat → Nat → Cx K := fun i j =>
  ofReal ((scale s i : K)⁻¹ * ((zAt i * zAt j + hAt i j : Int) : K) * (scale s j : K)⁻¹)
end

/-! ## Integer checks -/

theorem hAt_comm (i j : Nat) : hAt i j = hAt j i := by
  unfold hAt
  by_cases h : i = j
  · subst h; rfl
  · by_cases h1 : i ≤ j
    · rw [if_pos h1, if_neg (by omega)]
    · rw [if_neg h1, if_pos (by omega)]

theorem check_sums : ∀ r, r < 6 → ∀ d, d < 10 →
    (sum (21 - d) fun i => if active r i && active r (i + d) then hAt i (i + d) else 0) = 0 := by
  decide +kernel

/-- `8 (z zᵀ + H) - F²`. -/
def gram (s : Int) (i j : Nat) : Int :=
  8 * (zAt i * zAt j + hAt i j) - (if i = j then scale s i * scale s i else 0)

def entry (m : List (List Int)) (l i : Nat) : Int := (m.getD l []).getD i 0

theorem check_one : ∀ i, i < 21 →
    excess 21 (fun i j => 47 * 47 * gram 1 i j - sum 21 fun l => entry rows1 l i * entry rows1 l j) i ≤ 0 := by
  decide +kernel

theorem check_two : ∀ i, i < 21 →
    excess 21 (fun i j => 93 * 93 * gram 2 i j - sum 21 fun l => entry rows2 l i * entry rows2 l j) i ≤ 0 := by
  decide +kernel

theorem gram_comm (s : Int) (i j : Nat) : gram s i j = gram s j i := by
  unfold gram
  rw [hAt_comm i j, Int.mul_comm (zAt i)]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem check_bounds : ∀ s, s = 1 ∨ s = 2 → ∀ i, i < 21 →
    scale s i * scale s i ≤ zAt i * zAt i ∧ zAt i * zAt i ≤ 144 * (scale s i * scale s i) := by
  rintro s (rfl | rfl) <;> decide

/-- `4 / F²`. -/
def quad4 (s : Int) (i : Nat) : Int := if i % 5 = 0 ∧ s = 2 then 1 else 4

theorem quad4_mul {s : Int} (hs : s = 1 ∨ s = 2) (i : Nat) : quad4 s i * (scale s i * scale s i) = 4 := by
  unfold quad4 scale
  rcases hs with rfl | rfl <;> by_cases h : i % 5 = 0 <;> simp [h]

theorem check_energy1 : (sum 21 fun i => zAt i * zAt i * quad4 1 i) = 4 * 741 := by decide
theorem check_energy2 : (sum 21 fun i => zAt i * zAt i * quad4 2 i) = 4 * 645 := by decide
theorem check_trace1 : (sum 21 fun i => (zAt i * zAt i + hAt i i) * quad4 1 i) = 4 * 741 := by decide
theorem check_trace2 : (sum 21 fun i => (zAt i * zAt i + hAt i i) * quad4 2 i) = 4 * 627 := by decide

/-! ## The certificate over `K` -/
section
variable {K : Type} [OrderedField K]

theorem two_cases {s : Int} (hs : s = 1 ∨ s = 2) : 0 < s := by omega

theorem inv_sq {s : Int} (hs : s = 1 ∨ s = 2) (i : Nat) :
    ((4 : Int) : K) * ((scale s i : K)⁻¹ * (scale s i : K)⁻¹) = (quad4 s i : K) := by
  have h := mul_inv (scale s i : K) (ne_of_gt (cast_pos (scale_pos (two_cases hs) i)))
  rw [← quad4_mul hs i, cast_mul, cast_mul]
  generalize (scale s i : K)⁻¹ = a at *
  rw [show (quad4 s i : K) * ((scale s i : K) * scale s i) * (a * a) = quad4 s i * ((scale s i * a) * (scale s i * a)) by cring, h]
  cring

theorem signal_eq (s : Int) : signal K s = scaledSignal s fun i => ofReal (zAt i : K) := by
  funext i; exact ofReal_mul _ _

theorem competitor_eq (s : Int) :
    competitor K s = scaledMatrix s fun i j => ofReal ((zAt i * zAt j + hAt i j : Int) : K) := by
  funext i j; unfold competitor scaledMatrix; rw [ofReal_mul, ofReal_mul]

theorem competitor_hermitian (s : Int) : Hermitian 21 (competitor K s) := by
  intro i j _ _
  unfold competitor
  rw [conj_ofReal, hAt_comm i j, Int.mul_comm (zAt i)]; congr 1; cring

theorem quarter (n : Int) {a : K} (h : ((4 : Int) : K) * a = ((4 * n : Int) : K)) : a = n := by
  rw [cast_mul] at h
  exact STliFT.mul_cancel (cast_ne (by decide)) h

theorem signal_energy4 {s : Int} (hs : s = 1 ∨ s = 2) :
    ((4 : Int) : K) * energy 21 (signal K s) = ((sum 21 fun i => zAt i * zAt i * quad4 s i : Int) : K) := by
  unfold energy signal
  rw [← sum_mul_left, ← sum_cast]
  apply sum_congr; intro i _
  rw [normSq_ofReal, cast_mul, cast_mul, ← inv_sq hs]; cring

theorem competitor_trace4 {s : Int} (hs : s = 1 ∨ s = 2) :
    ((4 : Int) : K) * trace 21 (competitor K s) = ((sum 21 fun i => (zAt i * zAt i + hAt i i) * quad4 s i : Int) : K) := by
  unfold trace competitor
  rw [← sum_mul_left, ← sum_cast]
  apply sum_congr; intro i _
  rw [ofReal_re, cast_mul _ (quad4 s i), ← inv_sq hs]; cring

theorem energy_one : energy 21 (signal K 1) = ((741 : Int) : K) :=
  quarter _ (by rw [signal_energy4 (.inl rfl), check_energy1])
theorem energy_two : energy 21 (signal K 2) = ((645 : Int) : K) :=
  quarter _ (by rw [signal_energy4 (.inr rfl), check_energy2])
theorem trace_one : trace 21 (competitor K 1) = ((741 : Int) : K) :=
  quarter _ (by rw [competitor_trace4 (.inl rfl), check_trace1])
theorem trace_two : trace 21 (competitor K 2) = ((627 : Int) : K) :=
  quarter _ (by rw [competitor_trace4 (.inr rfl), check_trace2])

/-- `8 Y - 1` is positive semidefinite. -/
theorem competitor_margin {s : Int} (hs : s = 1 ∨ s = 2) (v : Nat → Cx K) :
    ((8 : Int) : K)⁻¹ * energy 21 v ≤ form 21 (competitor K s) v := by
  have h : 0 ≤ form 21 (fun i j => ofReal (gram s i j : K)) (scaledSignal s v) := by
    rcases hs with rfl | rfl
    · exact certificate (by decide) (fun i _ j _ => gram_comm 1 i j) check_one _
    · exact certificate (by decide) (fun i _ j _ => gram_comm 2 i j) check_two _
  have e : form 21 (fun i j => ofReal (gram s i j : K)) (scaledSignal s v) =
      ((8 : Int) : K) * form 21 (competitor K s) v + -energy 21 v := by
    rw [competitor_eq, form_scaled, ← form_scale]
    have : energy 21 v = form 21 (diag fun i => (scale s i : K) * scale s i) (scaledSignal s v) := by
      rw [form_diag]
      apply sum_congr; intro i _
      have h := mul_inv (scale s i : K) (ne_of_gt (cast_pos (scale_pos (two_cases hs) i)))
      unfold scaledSignal
      rw [normSq_mul, normSq_ofReal, ← mul_assoc, show (scale s i : K) * scale s i * ((scale s i : K)⁻¹ * (scale s i : K)⁻¹) =
        (scale s i * (scale s i : K)⁻¹) * (scale s i * (scale s i : K)⁻¹) by cring, h, one_mul, one_mul]
    rw [this, ← form_neg, ← form_add]
    apply form_congr; intro i j _ _
    unfold gram diag
    rw [Int.sub_eq_add_neg, cast_add, cast_mul, cast_neg, ofReal_add, ofReal_mul, ofReal_neg]
    congr 2
    split
    · rw [cast_mul]
    · rfl
  rw [e] at h
  have h8 : (0 : K) < ((8 : Int) : K) := cast_pos (by decide)
  have h1 := mul_nonneg (le_of_lt (inv_pos h8)) h
  refine nonneg_comb h1 ?_
  exact comb_mul (-form 21 (competitor K s) v) (inv_mul (ne_of_gt h8)) (by cring)

theorem competitor_autocorr {s : Int} (hs : s = 1 ∨ s = 2) (r : Nat) (hr : r < 6) (d : Nat) (hd : d < 10) :
    autocorr shape21 (window21 s) (competitor K s) r d =
      autocorr shape21 (window21 s) (outer (signal K s)) r d := by
  rw [competitor_eq, signal_eq]
  apply autocorr_eq_of_sums (two_cases hs) (E := fun i j => ofReal (hAt i j : K))
  · intro i j; unfold outer; rw [conj_ofReal, cast_add, cast_mul, ofReal_add, ofReal_mul]
  · have := congrArg (fun z : Int => ofReal (z : K)) (check_sums r hr d hd)
    dsimp only at this
    rw [← sum_cast, sum_ofReal] at this
    refine Eq.trans (sum_congr fun i _ => ?_) this
    split <;> rfl

theorem signal_bounds {s : Int} (hs : s = 1 ∨ s = 2) (i : Nat) (hi : i < 21) :
    1 ≤ normSq (signal K s i) ∧ normSq (signal K s i) ≤ ((144 : Int) : K) := by
  obtain ⟨h1, h2⟩ := check_bounds s hs i hi
  have hF := cast_pos (K := K) (scale_pos (two_cases hs) i)
  have h := mul_inv (scale s i : K) (ne_of_gt hF)
  have hp : 0 ≤ (scale s i : K)⁻¹ * (scale s i : K)⁻¹ := sq_nonneg _
  have h3 := mul_le_mul_left (cast_le (K := K) h1) hp
  have h4 := mul_le_mul_left (cast_le (K := K) h2) hp
  simp only [cast_mul] at h3 h4
  unfold signal
  rw [normSq_ofReal]
  generalize (scale s i : K)⁻¹ = a at *
  rw [show a * a * ((scale s i : K) * scale s i) = (scale s i * a) * (scale s i * a) by cring, h, mul_one] at h3
  rw [show a * a * (((144 : Int) : K) * ((scale s i : K) * scale s i)) = ((144 : Int) : K) * ((scale s i * a) * (scale s i * a)) by cring, h, mul_one, mul_one] at h4
  rw [show a * (zAt i : K) * (a * zAt i) = a * a * (zAt i * zAt i) by cring]
  exact ⟨h3, h4⟩

theorem ball_nonvanishing {s : Int} (hs : s = 1 ∨ s = 2) {h : Nat → Cx K} (hh : energy 21 h < ((250000 : Int) : K)⁻¹) :
    Nonvanishing 21 fun i => signal K s i + h i := by
  intro i hi e
  have e2 : h i = -signal K s i := comb e (by cring)
  have h1 : normSq (h i) ≤ energy 21 h := le_sum (f := fun i => normSq (h i)) (fun _ _ => normSq_nonneg _) hi
  rw [e2, normSq_neg] at h1
  have h2 := lt_of_le_of_lt (le_trans (signal_bounds hs i hi).1 h1) hh
  have hp : (0 : K) < ((250000 : Int) : K) := cast_pos (by decide)
  have h3 := mul_lt_mul_left h2 hp
  rw [mul_inv _ (ne_of_gt hp), mul_one, ← cast_one] at h3
  exact not_lt_of_le (cast_le (by decide)) h3

theorem ball_posDef {s : Int} (hs : s = 1 ∨ s = 2) {h : Nat → Cx K} (hh : energy 21 h < ((250000 : Int) : K)⁻¹) :
    PosDef 21 (shifted (competitor K s) (signal K s) h) := by
  refine shifted_posDef (competitor_hermitian s) (competitor_margin hs) (e := ((741 : Int) : K)) ?_ (le_of_lt hh)
    (inv_pos (cast_pos (z := 13600) (by decide))) (small_sum (by decide) (by decide) (by decide) (by decide))
  rcases hs with rfl | rfl
  · exact le_of_eq energy_one
  · rw [energy_two]; exact cast_le (by decide)

theorem ball_feasible {s : Int} (hs : s = 1 ∨ s = 2) {ζ : Cx K} (hζ : Unimodular ζ) (M : Nat)
    {h : Nat → Cx K} (hh : energy 21 h < ((250000 : Int) : K)⁻¹) :
    Feasible shape21 M (window21 s) ζ (fun i => signal K s i + h i) (shifted (competitor K s) (signal K s) h) := by
  refine ⟨(ball_posDef hs hh).posSemidef, ?_⟩
  refine sameData_of_autocorr shape21 _ hζ (shifted_hermitian (competitor_hermitian s) _ _) (fun r hr d hd _ => ?_) M
  rw [shape21_frames] at hr
  exact shifted_autocorr _ _ _ (competitor_autocorr hs r hr d hd)

theorem zero_ball : energy 21 (fun _ => (0 : Cx K)) < ((250000 : Int) : K)⁻¹ := by
  rw [energy, sum_eq_zero fun _ _ => normSq_zero]; exact inv_pos (cast_pos (by decide))

end
end STliFT

import STliFT.Gap21
import STliFT.Seed21
import STliFT.Limit
import STliFT.NearPair
/-!
# The final statements

`K` is an arbitrary ordered field, for instance the real numbers, and `Cx K` its complex numbers.
Signals and matrices are functions on the natural numbers of which only the entries below the length
count. `ζ` stands for `exp(-2πi/N)`. Most statements hold for every `ζ` of modulus one.

Definitions to read first: `Defs.lean`; for length 21 the taps `tap`, `window21` in
`Window21.lean`, the numbers `zList`, `hRows` in `Data.lean` and `signal`, `competitor` in `Gap21.lean`;
for the family `expNew`, `expOld`, `familyWindow`, `Admissible`, `keptSet` in `Frames.lean`;
for probabilities `Law`, `Beaten`, `TendsToZero` in `Law.lean` and `ruler`, `Exchangeable`,
`Archimedean` in `Growth.lean`.
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

/-- The lifted signal is feasible for its own data, so the least trace is at most `‖x‖²`. -/
theorem outer_feasible (s : Shape) (M : Nat) (w : Nat → Cx K) (ζ : Cx K) (x : Nat → Cx K) :
    Feasible s M w ζ x (outer x) ∧ trace s.N (outer x) = energy s.N x :=
  ⟨⟨outer_posSemidef _ _, fun r _ m _ _ => lifted_outer s w ζ x r m⟩, trace_outer _ _⟩

/-! ## Length 21, hop 5, width 10 -/

/-- The window has only the taps 1 and 2 at its ten positions. -/
theorem window_taps : (List.range 10).map (tap 2) = [2, 1, 1, 1, 1, 2, 1, 1, 1, 1] := by decide

/-- **Section 3, strict gap.** For the window with taps 1 and 2 the explicit signal has energy 645 and
entries of modulus between 1 and 12. The explicit matrix has trace 627, is positive definite and has the
same intensities in all six frames and at all frequencies. -/
theorem trace_gap (M : Nat) {ζ : Cx K} (hζ : Unimodular ζ) :
    energy 21 (signal K 2) = ((645 : Int) : K) ∧ trace 21 (competitor K 2) = ((627 : Int) : K) ∧
    (∀ i, i < 21 → 1 ≤ normSq (signal K 2 i) ∧ normSq (signal K 2 i) ≤ ((12 * 12 : Int) : K)) ∧
    PosDef 21 (competitor K 2) ∧ SameData shape21 M (window21 2) ζ (signal K 2) (competitor K 2) := by
  have h8 : (0 : K) < ((8 : Int) : K)⁻¹ := inv_pos (cast_pos (by decide))
  refine ⟨energy_two, trace_two, signal_bounds (.inr rfl), posDef_of_margin (competitor_hermitian 2) h8 (competitor_margin (.inr rfl)), ?_⟩
  exact sameData_of_autocorr shape21 _ hζ (competitor_hermitian 2)
    (fun r hr d hd _ => competitor_autocorr (.inr rfl) r (by rwa [shape21_frames] at hr) d hd) M

/-- **Section 3, open set.** The same for all signals `x + h` with `‖h‖ < 1/500`, with the matrix
`Y + (x + h)(x + h)* - x x*`. All these signals are nonvanishing, and the trace is smaller by 18. -/
theorem trace_gap_ball (M : Nat) {ζ : Cx K} (hζ : Unimodular ζ) (h : Nat → Cx K)
    (hh : energy 21 h < ((500 * 500 : Int) : K)⁻¹) :
    Nonvanishing 21 (fun i => signal K 2 i + h i) ∧
    PosDef 21 (shifted (competitor K 2) (signal K 2) h) ∧
    Feasible shape21 M (window21 2) ζ (fun i => signal K 2 i + h i) (shifted (competitor K 2) (signal K 2) h) ∧
    trace 21 (shifted (competitor K 2) (signal K 2) h) + ((18 : Int) : K) = energy 21 fun i => signal K 2 i + h i := by
  refine ⟨ball_nonvanishing (.inr rfl) hh, ball_posDef (.inr rfl) hh, ball_feasible (.inr rfl) hζ M hh, ?_⟩
  rw [shifted_trace, trace_two, energy_two]
  generalize energy 21 (fun k => signal K 2 k + h k) = e
  cring

/-- Consequence: for no signal in this ball is the lifted signal a minimizer of the trace. -/
theorem lift_not_minimal (M : Nat) {ζ : Cx K} (hζ : Unimodular ζ) (h : Nat → Cx K)
    (hh : energy 21 h < ((500 * 500 : Int) : K)⁻¹) :
    ¬ Minimizer shape21 M (window21 2) ζ (fun i => signal K 2 i + h i) (outer fun i => signal K 2 i + h i) := by
  obtain ⟨_, _, hf, ht⟩ := trace_gap_ball M hζ h hh
  intro hm
  have h1 := hm.2 _ hf
  rw [show trace shape21.N (outer fun i => signal K 2 i + h i) = energy 21 fun i => signal K 2 i + h i from trace_outer _ _, ← ht] at h1
  exact not_lt_of_le h1 (pos_comb (cast_pos (K := K) (z := 18) (by decide)) (by show _ + _ + -trace 21 _ = _; cring))

/-- **Section 3, unit taps.** Here all 21 frequencies are used and `ζ` is a primitive 21st root of unity. The signal has
energy 741. In a ball of radius 1/500 the lifted signal and the positive definite matrix are two
different minimizers of the trace. -/
theorem two_minimizers {ζ : Cx K} (hζ : Primitive 21 ζ) (h : Nat → Cx K)
    (hh : energy 21 h < ((500 * 500 : Int) : K)⁻¹) :
    Nonvanishing 21 (fun i => signal K 1 i + h i) ∧
    PosDef 21 (shifted (competitor K 1) (signal K 1) h) ∧
    Minimizer shape21 21 (window21 1) ζ (fun i => signal K 1 i + h i) (outer fun i => signal K 1 i + h i) ∧
    Minimizer shape21 21 (window21 1) ζ (fun i => signal K 1 i + h i) (shifted (competitor K 1) (signal K 1) h) ∧
    shifted (competitor K 1) (signal K 1) h 0 1 ≠ outer (fun i => signal K 1 i + h i) 0 1 := by
  have hf := ball_feasible (K := K) (.inl rfl) hζ.1 21 hh
  have all : ∀ Z, Feasible shape21 21 (window21 1) ζ (fun i => signal K 1 i + h i) Z → trace 21 Z = energy 21 fun i => signal K 1 i + h i :=
    fun Z hZ => unit_trace hζ hZ.2
  refine ⟨ball_nonvanishing (.inl rfl) hh, ball_posDef (.inl rfl) hh, ⟨(outer_feasible shape21 21 _ ζ _).1, fun Z hZ => ?_⟩, ⟨hf, fun Z hZ => ?_⟩, ?_⟩
  · exact le_of_eq ((trace_outer _ _).trans (all Z hZ).symm)
  · exact le_of_eq ((all _ hf).trans (all Z hZ).symm)
  · intro e
    have e1 : competitor K 1 0 1 = outer (signal K 1) 0 1 := by
      unfold shifted at e; exact comb e (by cring)
    unfold competitor outer signal at e1
    rw [conj_ofReal, ← ofReal_mul] at e1
    have e2 := ofReal_inj e1
    have s0 : ∀ i, ((scale 1 i : Int) : K)⁻¹ ≠ 0 := fun i => inv_ne_zero (cast_ne (Int.ne_of_gt (scale_pos (by decide) i)))
    have e3 : (((hAt 0 1 : Int)) : K) = 0 := by
      apply STliFT.mul_cancel (STliFT.mul_ne_zero (s0 0) (s0 1))
      rw [CRing.mul_comm _ 0, zero_mul]
      rw [cast_add, cast_mul] at e2
      exact comb e2 (by cring)
    exact cast_ne (by decide) e3

/-- **Section 2.** For every `z = u + h` with `‖h‖ < 10⁻⁶` the matrix `D + z z* - u u*` is positive definite and,
after division by `F`, has the data of `F⁻¹ z` for the windows with taps 1, and with taps 1 and 2. For the second
window the trace is smaller by `30603/200000`. -/
theorem sparse_gap (M : Nat) {ζ : Cx K} (hζ : Unimodular ζ) (h : Nat → Cx K)
    (hh : energy 21 h < ((1000000 * 1000000 : Int) : K)⁻¹) :
    (∀ s : Int, s = 1 ∨ s = 2 → PosDef 21 (seedMatrix (K := K) s h) ∧
      SameData shape21 M (window21 s) ζ (scaledSignal s fun i => seed K i + h i) (seedMatrix s h)) ∧
    energy 21 (scaledSignal 2 fun i => seed K i + h i) = trace 21 (seedMatrix (K := K) 2 h) +
      ((30603 : Int) : K) * ((200000 : Int) : K)⁻¹ := by
  refine ⟨fun s hs => ?_, seed_gap h⟩
  have hs0 : 0 < s := by omega
  have hp := scaled_posDef (K := K) hs0 (seed_posDef_unscaled hh)
  exact ⟨hp, sameData_of_autocorr shape21 _ hζ hp.1 (fun r hr d hd _ => seed_autocorr hs0 h r d (by rwa [shape21_frames] at hr) hd) M⟩

/-- **Section 2, unit taps.** For a primitive 21st root of unity the lifted signal `z z*` and the matrix
`D + z z* - u u*` are two different minimizers of the trace. (`F` is the identity here.) -/
theorem sparse_tie {ζ : Cx K} (hζ : Primitive 21 ζ) (h : Nat → Cx K)
    (hh : energy 21 h < ((1000000 * 1000000 : Int) : K)⁻¹) :
    Minimizer shape21 21 (window21 1) ζ (scaledSignal 1 fun i => seed K i + h i) (outer (scaledSignal 1 fun i => seed K i + h i)) ∧
    Minimizer shape21 21 (window21 1) ζ (scaledSignal 1 fun i => seed K i + h i) (seedMatrix 1 h) ∧
    seedMatrix (K := K) 1 h 0 4 ≠ outer (scaledSignal 1 fun i => seed K i + h i) 0 4 := by
  obtain ⟨hp, hd⟩ := (sparse_gap 21 hζ.1 h hh).1 1 (.inl rfl)
  have hf : Feasible shape21 21 (window21 1) ζ (scaledSignal 1 fun i => seed K i + h i) (seedMatrix 1 h) := ⟨hp.posSemidef, hd⟩
  have all : ∀ Z, Feasible shape21 21 (window21 1) ζ (scaledSignal 1 fun i => seed K i + h i) Z →
      trace 21 Z = energy 21 (scaledSignal 1 fun i => seed K i + h i) := fun Z hZ => unit_trace hζ hZ.2
  refine ⟨⟨(outer_feasible shape21 21 _ ζ _).1, fun Z hZ => ?_⟩, ⟨hf, fun Z hZ => ?_⟩, ?_⟩
  · exact le_of_eq ((trace_outer _ _).trans (all Z hZ).symm)
  · exact le_of_eq ((all _ hf).trans (all Z hZ).symm)
  · intro e
    rw [outer_scaled] at e
    unfold seedMatrix scaledMatrix at e
    have s0 : ∀ i, ofReal ((scale 1 i : Int) : K)⁻¹ ≠ 0 := fun i e => inv_ne_zero (cast_ne (Int.ne_of_gt (scale_pos (by decide) i))) (ofReal_inj e)
    have e1 : shifted (block K) (seed K) h 0 4 = outer (fun i => seed K i + h i) 0 4 := by
      apply Cx.mul_cancel (Cx.mul_ne_zero (s0 0) (s0 4))
      exact comb e (by cring)
    have e2 : block K 0 4 = outer (seed K) 0 4 := by
      unfold shifted at e1; exact comb e1 (by cring)
    rw [seed_outer] at e2
    have e3 := ofReal_inj e2
    rw [CRing.mul_comm _ ((50000 : Int) : K)⁻¹, CRing.mul_comm _ ((50000 : Int) : K)⁻¹] at e3
    have e4 := STliFT.mul_cancel (inv_ne_zero (cast_ne (by decide))) e3
    have e5 : ((blockInt 0 4 - 5 * (seedInt 0 * seedInt 4) : Int) : K) = 0 := by
      rw [Int.sub_eq_add_neg, cast_add, cast_neg, ← e4, add_neg]
    exact cast_ne (by decide) e5

/-- `10⁻⁹` at the zeros of `u`. -/
def fill (K : Type) [OrderedField K] : Nat → Cx K := fun i => ofReal (((if seedInt i = 0 then 1 else 0 : Int) : K) * ((1000000000 : Int) : K)⁻¹)

/-- The filled example of Section 2 is nonvanishing and at a distance `4 · 10⁻⁹` from `u`. -/
theorem filled_example : Nonvanishing 21 (fun i => seed K i + fill K i) ∧
    energy 21 (fill K) = ((16 : Int) : K) * ((1000000000 * 1000000000 : Int) : K)⁻¹ ∧
    energy 21 (fill K) < ((1000000 * 1000000 : Int) : K)⁻¹ := by
  have big : (1000000000 : Int) ≠ 0 := by decide
  have h1 : energy 21 (fill K) = ((16 : Int) : K) * ((1000000000 * 1000000000 : Int) : K)⁻¹ := by
    have c : (sum 21 fun i => if seedInt i = 0 then (1 : Int) else 0) = 16 := by decide
    rw [inv_product (c := 1000000000 * 1000000000) big big rfl, ← c, ← sum_cast, ← sum_mul_right]
    apply sum_congr; intro i _
    unfold fill; rw [normSq_ofReal]
    split
    · rw [cast_one]; cring
    · rw [cast_zero]; cring
  refine ⟨fun i hi e => ?_, h1, ?_⟩
  · have e1 := congrArg Cx.re e
    unfold seed fill at e1
    simp only [add_re, ofReal_re, zero_re] at e1
    by_cases h0 : seedInt i = 0
    · rw [h0, if_pos rfl, cast_zero, cast_one, zero_mul, one_mul, zero_add] at e1
      exact inv_ne_zero (cast_ne big) e1
    · rw [if_neg h0, cast_zero, zero_mul, add_zero] at e1
      exact STliFT.mul_ne_zero (cast_ne h0) (inv_ne_zero (cast_ne (by decide))) e1
  · rw [h1]
    have hq : (0 : K) < ((1000000000 * 1000000000 : Int) : K) := cast_pos (by decide)
    have hc : (0 : K) < ((1000000 * 1000000 : Int) : K) := cast_pos (by decide)
    have h2 := mul_lt_mul_left (cast_lt (K := K) (a := 16 * (1000000 * 1000000)) (b := 1000000000 * 1000000000) (by decide)) (mul_pos _ _ (inv_pos hq) (inv_pos hc))
    have e1 := inv_mul (ne_of_gt hq)
    have e2 := inv_mul (ne_of_gt hc)
    rw [cast_mul 16] at h2
    generalize ((1000000000 * 1000000000 : Int) : K)⁻¹ = a at *
    generalize ((1000000 * 1000000 : Int) : K)⁻¹ = b at *
    rw [show a * b * (((16 : Int) : K) * ((1000000 * 1000000 : Int) : K)) = ((16 : Int) : K) * a * (b * ((1000000 * 1000000 : Int) : K)) by cring, e2, mul_one,
      show a * b * ((1000000000 * 1000000000 : Int) : K) = (a * ((1000000000 * 1000000000 : Int) : K)) * b by cring, e1, one_mul] at h2
    exact h2

/-! ## The family of windows -/

/-- **Section 4.** The window `w(t)` is given by the table of Section 4. For every nonvanishing signal and every `ε > 0` there is a `δ > 0`
such that for `0 < t < δ` some positive definite matrix has all intensities of `x` for the window `w(t)` and
trace below `E_J(x) + ε`. Moreover `E_J(x) < ‖x‖²`. -/
theorem family {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q)
    {x : Nat → Cx K} (hx : Nonvanishing (T * L + 1) x) :
    keptEnergy L T S P Q x < energy (T * L + 1) x ∧
    ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧ ∀ t, 0 < t → t < δ → ∃ Y : Nat → Nat → Cx K,
      PosDef (T * L + 1) Y ∧ trace (T * L + 1) Y < keptEnergy L T S P Q x + ε ∧
      ∀ (M : Nat) (ζ : Cx K), Unimodular ζ → SameData (halfShape L T) M (familyWindow L S P Q t) ζ x Y := by
  refine ⟨keptEnergy_lt A hx, fun ε hε => ?_⟩
  obtain ⟨δ, d0, d1⟩ := family_bound A hx hε
  refine ⟨δ, d0, fun t h1 h2 => ?_⟩
  obtain ⟨Y, hY, ⟨ν, n0, n1⟩, ht, he⟩ := d1 t h1 h2
  refine ⟨Y, posDef_of_margin hY n0 n1, ht, fun M ζ hζ => ?_⟩
  exact sameData_of_autocorr _ _ hζ hY (fun r hr d hd _ => he r (by rwa [halfShape_frames A.hop] at hr) d hd) M

/-! The remaining final statements are proved in other files and only listed here. -/

-- Section 1: intensities at all `N` frequencies and autocorrelations determine each other
#check @lifted_iff_autocorr
-- Section 5: smaller trace for all signals near `x` and all windows near `w(t)`
#check @family_near
-- Section 6: probability of failure at fixed size
#check @failure_probability
-- Section 6: growing dimensions
#check @trace_fraction_at
#check @trace_fraction

end STliFT

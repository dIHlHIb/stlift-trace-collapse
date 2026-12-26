import STliFT.Correct
/-!
# The theorem of Section 4
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

/-- `E_J(x) = Σ_{i ∈ J} |x i|²`, the energy at the positions `S ∪ {P, Q}`. -/
def keptEnergy (L T : Nat) (S : Nat → Bool) (P Q : Nat) (x : Nat → Cx K) : K :=
  partEnergy (T * L + 1) (keptSet L S P Q) x

theorem keptEnergy_lt {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q) {x : Nat → Cx K}
    (hx : Nonvanishing (T * L + 1) x) : keptEnergy L T S P Q x < energy (T * L + 1) x := by
  obtain ⟨i, h1, h2⟩ := kept_proper A
  exact partEnergy_lt h1 h2 (hx i h1)

/-- Section 4: for every nonvanishing signal and every `ε > 0`, for all sufficiently small `t` there is a
positive definite matrix (with a margin `ν`) with the data of `x` for the window `w(t)` and trace below `E_J(x) + ε`. -/
theorem family_bound {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q)
    {x : Nat → Cx K} (hx : Nonvanishing (T * L + 1) x) {ε : K} (hε : 0 < ε) :
    ∃ δ : K, 0 < δ ∧ ∀ t, 0 < t → t < δ → ∃ Y : Nat → Nat → Cx K,
      Hermitian (T * L + 1) Y ∧ (∃ ν : K, 0 < ν ∧ ∀ v, ν * energy (T * L + 1) v ≤ form (T * L + 1) Y v) ∧
      trace (T * L + 1) Y < keptEnergy L T S P Q x + ε ∧
      (∀ r, r < T + 2 → ∀ d, d < 2 * L → autocorr (halfShape L T) (familyWindow L S P Q t) Y r d =
        autocorr (halfShape L T) (familyWindow L S P Q t) (outer x) r d) := by
  have two : (0 : K) < ((2 : Int) : K) := cast_pos (by decide)
  have hh : 0 < ((2 : Int) : K)⁻¹ * ε := mul_pos _ _ (inv_pos two) hε
  obtain ⟨Y0, μ, y1, y2, y3, y4, y5, y6⟩ := exists_base (kept := keptSet L S P Q) (fixed := fixedSet L T P Q)
    (fixed_kept A) hx hh
  let E : Nat → Nat → Cx K := fun i j => outer x i j + -Y0 i j
  have hE : Hermitian (T * L + 1) E := (outer_hermitian _ x).add y1.neg
  have hd : ∀ i, fixedSet L T P Q i = true → E i i = 0 := fun i hi => by
    simp only [E]; rw [y5 i hi, add_neg]
  have ho : ∀ i j, i ≠ j → keptSet L S P Q i = true → keptSet L S P Q j = true →
      (fixedSet L T P Q i = false ∨ fixedSet L T P Q j = false) → E i j = 0 := fun i j h1 h2 h3 h4 => by
    simp only [E]; rw [y6 i j h1 h2 h3 h4, add_neg]
  obtain ⟨δ, d0, d1⟩ := perturb (D := fun t => corr L T S P Q E t) y2 y3
    (fun i _ j _ => corr_order A hd ho i j) hh
  refine ⟨δ, d0, fun t h1 h2 => ?_⟩
  obtain ⟨hs, p1, p2⟩ := d1 t h1 h2
  refine ⟨fun i j => Y0 i j + corr L T S P Q E t i j, y1.add (corr_hermitian _ E t), p1, ?_, fun r hr d hd2 => ?_⟩
  · refine lt_of_lt_of_le p2 (nonneg_comb (sub_nonneg (le_of_lt y4)) ?_)
    unfold keptEnergy
    exact comb_mul (-ε) (inv_mul (ne_of_gt two)) (by rw [show ((2 : Int) : K) = 1 + 1 by cring]; cring)
  · rw [autocorr_add]
    have e : autocorr (halfShape L T) (familyWindow L S P Q t) (corr L T S P Q E t) r d = rho L T S P Q E r d t := by
      by_cases h0 : d = 0
      · subst h0; exact corr_diag_eq A hE hd hs r hr
      · exact corr_lag_eq A hs ho r d hr (by omega) hd2
    rw [e]
    show _ + autocorr _ _ (fun i j => outer x i j + -Y0 i j) r d = _
    rw [autocorr_add, autocorr_neg]; cring

end STliFT

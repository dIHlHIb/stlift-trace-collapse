import STliFT.Near
/-!
# Section 5, last part: the theorem on pairs near a given pair
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

/-- If all taps are nonzero, the last two diagonal equations are independent, and `Y` is positive definite
with the data of `x` and smaller trace, then such a matrix exists for all signals and windows nearby. -/
theorem near_core {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q) {w x : Nat → Cx K}
    (hw : ∀ k, k < 2 * L → w k ≠ 0) (hD : detG L P Q w ≠ 0) {Y : Nat → Nat → Cx K} {ν : K}
    (hY : Hermitian (T * L + 1) Y) (hν : 0 < ν) (hm : ∀ v, ν * energy (T * L + 1) v ≤ form (T * L + 1) Y v)
    (ht : trace (T * L + 1) Y < energy (T * L + 1) x)
    (he : ∀ r, r < T + 2 → ∀ d, d < 2 * L → autocorr (halfShape L T) w Y r d = autocorr (halfShape L T) w (outer x) r d) :
    ∃ ρ : K, 0 < ρ ∧ ∀ h g, energy (T * L + 1) h < ρ → energy (2 * L) g < ρ → ∀ (M : Nat) (ζ : Cx K), Unimodular ζ →
      Beaten (halfShape L T) M (fun k => w k + g k) ζ (fun i => x i + h i) (energy (T * L + 1) fun i => x i + h i) := by
  let E : (Nat → Cx K) → Nat → Nat → Cx K := fun h i j => outer (fun k => x k + h k) i j + -Y i j
  let R : (Nat → Cx K) → (Nat → Cx K) → Nat → Nat → Cx K := fun h g r d => autocorr (halfShape L T) (fun k => w k + g k) (E h) r d
  have hE : ∀ h, Hermitian (T * L + 1) (E h) := fun h => (outer_hermitian _ _).add hY.neg
  have hR : ∀ r d, r < T + 2 → d < 2 * L → Tends (T * L + 1) (2 * L) (fun h g => R h g r d) 0 := by
    intro r d hr hd
    have hf : ∀ i, Tends (T * L + 1) (2 * L) (fun _ g => frame (halfShape L T) (fun k => w k + g k) r i) (frame (halfShape L T) w r i) := by
      intro i
      unfold frame
      by_cases c : i ≤ r * (halfShape L T).L ∧ r * (halfShape L T).L - i < (halfShape L T).W
      · simp only [if_pos c]; exact Tends.second w c.2
      · simp only [if_neg c]; exact Tends.const 0
    have lim : Tends (T * L + 1) (2 * L) (fun h g => R h g r d) (autocorr (halfShape L T) w (fun i j => outer x i j + -Y i j) r d) := by
      refine Tends.sum fun i hi => ?_
      have hi : i < T * L + 1 - d := hi
      exact ((hf i).mul (hf (i + d)).conj).mul (((Tends.first x (by omega)).mul (Tends.first x (by omega)).conj).add (Tends.const _))
    refine lim.value ?_
    rw [autocorr_add, autocorr_neg, he r hr d hd, add_neg]
  -- choose the size of the correction
  have gap := sub_pos ht
  obtain ⟨a, ha, hae⟩ := halves gap
  obtain ⟨η, e0, e1, e2⟩ := exists_min hν ha
  obtain ⟨l, l0, _, _, l3⟩ := exists_small e0 (natCast_nonneg (T * L + 1))
  obtain ⟨r1, p1, q1⟩ := near_all (N := T * L + 1) (M := 2 * L) (n := T * L + 1)
    (p := fun i h g => ∀ j, j < T * L + 1 → normSq (corrG L T S P Q (fun k => w k + g k) (R h g) i j) ≤ l * l)
    fun i _ => near_all fun j _ => by
      obtain ⟨ρ, h1, h2⟩ := tends_corr A hw hD hR i j (l * l) (mul_pos _ _ l0 l0)
      exact ⟨ρ, h1, fun h g u v => by
        have := h2 h g u v
        rw [neg_zero, add_zero] at this
        exact le_of_lt this⟩
  obtain ⟨r2, p2, q2⟩ := near_all (N := T * L + 1) (M := 2 * L) (n := 2 * L) (p := fun k _ g => w k + g k ≠ 0)
    fun k hk => (Tends.second w hk).nonzero (hw k hk)
  obtain ⟨r3, p3, q3⟩ := (tends_det (N := T * L + 1) (w := w) A).nonzero fun e => hD (ofReal_inj e)
  obtain ⟨r4, p4, q4⟩ := energy_continuous (T * L + 1) x a ha
  obtain ⟨s1, t1, u1, v1⟩ := exists_min p1 p2
  obtain ⟨s2, t2, u2, v2⟩ := exists_min p3 p4
  obtain ⟨ρ, t3, u3, v3⟩ := exists_min t1 t2
  refine ⟨ρ, t3, fun h g hh hg M ζ hζ => ?_⟩
  have small := q1 h g (lt_of_lt_of_le hh (le_trans u3 u1)) (lt_of_lt_of_le hg (le_trans u3 u1))
  have hw' := q2 h g (lt_of_lt_of_le hh (le_trans u3 v1)) (lt_of_lt_of_le hg (le_trans u3 v1))
  have hD' := q3 h g (lt_of_lt_of_le hh (le_trans v3 u2)) (lt_of_lt_of_le hg (le_trans v3 u2))
  have hx' := (q4 h (lt_of_lt_of_le hh (le_trans v3 v2))).1
  let W : Nat → Cx K := fun k => w k + g k
  let D := corrG L T S P Q W (R h g)
  have hDh : Hermitian (T * L + 1) D := corrG_hermitian W _ _
  have hH : Hermitian (T * L + 1) fun i j => Y i j + D i j := hY.add hDh
  have hν' : 0 < ν + -(l * natCast (T * L + 1)) := sub_pos (lt_of_lt_of_le l3 e1)
  have hm' : ∀ v, (ν + -(l * natCast (T * L + 1))) * energy (T * L + 1) v ≤ form (T * L + 1) (fun i j => Y i j + D i j) v := by
    intro v
    rw [form_add]
    exact nonneg_comb (add_nonneg (sub_nonneg (hm v)) (sub_nonneg (form_small l0 small v))) (by cring)
  refine ⟨fun i j => Y i j + D i j, _, hν', hm', ⟨(posDef_of_margin hH hν' hm').posSemidef, ?_⟩, ?_⟩
  · refine sameData_of_autocorr _ _ hζ hH (fun r hr d hd _ => ?_) M
    rw [halfShape_frames A.hop] at hr
    have hd : d < 2 * L := hd
    have e : autocorr (halfShape L T) W D r d = R h g r d := by
      by_cases h0 : d = 0
      · subst h0
        exact corrG_zero A W hw' (fun e => hD' (by rw [show detG L P Q (fun k => w k + g k) = 0 from e]; rfl)) (R h g)
          (fun r => autocorr_real (halfShape L T) W (hE h) r) r hr
      · exact corrG_lag A W hw' (R h g) (fun r d h1 h2 => autocorr_support A W (E h) r d h1 h2) r d hr (by omega) hd
    show autocorr (halfShape L T) W (fun i j => Y i j + D i j) r d = autocorr (halfShape L T) W (outer fun i => x i + h i) r d
    rw [autocorr_add, e]
    show _ + autocorr (halfShape L T) W (fun i j => outer (fun k => x k + h k) i j + -Y i j) r d = _
    rw [autocorr_add, autocorr_neg]; cring
  · have h1 : trace (T * L + 1) (fun i j => Y i j + D i j) = trace (T * L + 1) Y + trace (T * L + 1) D := by
      unfold trace; rw [← sum_add]; rfl
    have h2 := lt_of_le_of_lt (trace_small l0 small) (lt_of_lt_of_le l3 e2)
    show trace (T * L + 1) (fun i j => Y i j + D i j) < _
    rw [h1]
    exact pos_comb (add_pos (sub_pos h2) (sub_pos hx')) (comb hae.symm (by cring))

theorem family_taps {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q) {t : K} (h0 : 0 < t) (h1 : t < 1) :
    (∀ k, k < 2 * L → familyWindow L S P Q t k ≠ 0) ∧ detG L P Q (familyWindow L S P Q t) ≠ 0 := by
  have hp := A.P_range
  have hq := A.Q_range
  refine ⟨fun k _ e => ne_of_gt (pow_pos h0 _) (ofReal_inj e), ?_⟩
  have val : ∀ k, normSq (familyWindow L S P Q t k) = t ^ ((if k < L then expNew S P (L - k) else expOld S P Q (2 * L - k)) * 2) := by
    intro k; unfold familyWindow; rw [normSq_ofReal, pow_mul]; cring
  obtain ⟨p1, p2⟩ := exp_P (Q := Q) A.P_notin
  obtain ⟨q1, q2⟩ := exp_Q A.Q_notin A.distinct
  unfold detG
  rw [val, val, val, val, if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show L - (L - P) = P by omega, show 2 * L - (2 * L - Q) = Q by omega, show 2 * L - (2 * L - P) = P by omega,
    show L - (L - Q) = Q by omega, p1, p2, q1, q2]
  apply ne_of_gt
  have h2 : t ^ 70 < 1 := by
    have := mul_le_mul_right (pow_le_one h0 (le_of_lt h1) 69) (le_of_lt h0)
    rw [one_mul] at this
    exact lt_of_le_of_lt this h1
  refine lt_of_lt_of_le (mul_pos _ _ (pow_pos h0 10) (sub_pos h2)) (le_of_eq ?_)
  show t ^ 10 * (1 + -t ^ 70) = t ^ 0 * t ^ 10 + -(t ^ 40 * t ^ 40)
  cring

/-- Section 5, "Perturbations of both inputs": for every nonvanishing `x` and every sufficiently small `t`,
all signals near `x` have a positive definite matrix of smaller trace with the same data for all windows
near `w(t)`, complex windows included. -/
theorem family_near {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q)
    {x : Nat → Cx K} (hx : Nonvanishing (T * L + 1) x) :
    ∃ δ : K, 0 < δ ∧ ∀ t, 0 < t → t < δ → ∃ ρ : K, 0 < ρ ∧ ∀ h g : Nat → Cx K,
      energy (T * L + 1) h < ρ → energy (2 * L) g < ρ → ∀ (M : Nat) (ζ : Cx K), Unimodular ζ →
        Beaten (halfShape L T) M (fun k => familyWindow L S P Q t k + g k) ζ (fun i => x i + h i)
          (energy (T * L + 1) fun i => x i + h i) := by
  obtain ⟨δ, d0, d1⟩ := family_bound A hx (sub_pos (keptEnergy_lt A hx))
  obtain ⟨δ', e0, e1, e2⟩ := exists_min d0 (zero_lt_one (K := K))
  refine ⟨δ', e0, fun t h1 h2 => ?_⟩
  obtain ⟨Y, hY, ⟨ν, n0, n1⟩, ht, he⟩ := d1 t h1 (lt_of_lt_of_le h2 e1)
  obtain ⟨hw, hD⟩ := family_taps A h1 (lt_of_lt_of_le h2 e2)
  refine near_core A hw hD hY n0 n1 (lt_of_lt_of_le ht (le_of_eq (by cring))) he

end STliFT

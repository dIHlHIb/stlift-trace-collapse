import STliFT.Growth
/-!
# Section 6, last part: the limit `m → ∞`
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

/-- `|J| m ≤ 5 N` for the sizes of Section 6. -/
theorem share_bound {m T : Nat} (hm : 3 ≤ m) (hT : 1 ≤ T) : (1 + T * (2 * m + 2)) * m ≤ 5 * (T * (m * m + 1) + 1) := by
  have hq := Nat.mul_le_mul_right m hm
  have h : (2 * m + 2) * m ≤ 4 * (m * m + 1) := by rw [Nat.add_mul, Nat.mul_assoc]; omega
  have h1 := Nat.mul_le_mul_left T h
  have h2 : (1 + T * (2 * m + 2)) * m = m + T * ((2 * m + 2) * m) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have h3 : T * (4 * (m * m + 1)) = 4 * (T * (m * m + 1)) := Nat.mul_left_comm _ _ _
  have h4 := Nat.mul_le_mul_right (m * m + 1) hT
  rw [h2]
  rw [h3] at h1
  omega

theorem ratio_bound {j n m a f : K} (hn : 0 < n) (hm : 0 < m) (ha : 0 < a) (h : j * m ≤ f * n) :
    j * (n * a)⁻¹ ≤ f * m⁻¹ * a⁻¹ := by
  have hp := mul_pos _ _ hn ha
  have e1 := mul_inv _ (ne_of_gt hp)
  have e2 := mul_inv _ (ne_of_gt hm)
  have e3 := mul_inv _ (ne_of_gt ha)
  have := mul_le_mul_left h (le_of_lt (mul_pos _ _ (inv_pos hm) (inv_pos hp)))
  generalize (n * a)⁻¹ = y at *
  generalize m⁻¹ = z at *
  rw [show z * y * (j * m) = (m * z) * (j * y) by cring, e2, one_mul] at this
  refine le_trans this (le_of_eq ?_)
  rw [show f * z * a⁻¹ = f * z * a⁻¹ * (n * a * y) by rw [e1, mul_one],
    show f * z * a⁻¹ * (n * a * y) = f * z * n * y * (a * a⁻¹) by cring, e3]
  cring

/-- Section 6, growing dimensions. `T ≥ 4` is fixed, `L = m² + 1`, `S` is the ruler, `P m ≠ Q m` are
positions outside `S`, and `μ m` are exchangeable laws giving nonvanishing signals probability one.
There are windows, one for each `m`, such that for every `η > 0` the probability that the
data of `x` have a positive definite matrix of trace below `η ‖x‖²` tends to one. -/
theorem trace_fraction (hK : Archimedean K) {T : Nat} (hT : 4 ≤ T) (P Q : Nat → Nat)
    (hP : ∀ m, 3 ≤ m → 1 ≤ P m ∧ P m ≤ m * m + 1 ∧ ruler m (P m) = false)
    (hQ : ∀ m, 3 ≤ m → 1 ≤ Q m ∧ Q m ≤ m * m + 1 ∧ ruler m (Q m) = false) (hPQ : ∀ m, 3 ≤ m → P m ≠ Q m)
    (μ : (m : Nat) → Law K (T * (m * m + 1) + 1))
    (hμ : ∀ m, 3 ≤ m → (μ m).prob (Nonvanishing (T * (m * m + 1) + 1)) = 1) (hE : ∀ m, 3 ≤ m → Exchangeable (μ m))
    (M : Nat → Nat) (ζ : Nat → Cx K) (hζ : ∀ m, Unimodular (ζ m)) :
    ∃ t : Nat → K, (∀ m, 3 ≤ m → 0 < t m ∧ t m < (natCast m)⁻¹) ∧
      ∀ η κ : K, 0 < η → 0 < κ → ∃ m0, ∀ m, m0 ≤ m →
        1 < (μ m).prob (fun x => Beaten (halfShape (m * m + 1) T) (M m) (familyWindow (m * m + 1) (ruler m) (P m) (Q m) (t m))
          (ζ m) x (η * energy (T * (m * m + 1) + 1) x)) + κ := by
  have step : ∀ m, ∃ t : K, 3 ≤ m → 0 < t ∧ t < (natCast m)⁻¹ ∧ ∀ η : K, (natCast m)⁻¹ < η →
      1 < (μ m).prob (fun x => Beaten (halfShape (m * m + 1) T) (M m) (familyWindow (m * m + 1) (ruler m) (P m) (Q m) t)
          (ζ m) x (η * energy (T * (m * m + 1) + 1) x)) +
        ((natCast m)⁻¹ + natCast (1 + T * (2 * m + 2)) * (natCast (T * (m * m + 1) + 1) * (η + -(natCast m)⁻¹))⁻¹) := by
    intro m
    by_cases hm : 3 ≤ m
    · obtain ⟨p1, p2, p3⟩ := hP m hm
      obtain ⟨q1, q2, q3⟩ := hQ m hm
      obtain ⟨t, t0, t1, t2⟩ := trace_fraction_at hK (ruler_admissible hm hT ⟨p1, p2⟩ ⟨q1, q2⟩ p3 q3 (hPQ m hm)) (μ m) (hμ m hm) (hE m hm)
        (m := m) (by omega) (M m) (hζ m)
      rw [count_ruler (by omega)] at t2
      exact ⟨t, fun _ => ⟨t0, t1, t2⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  refine ⟨fun m => Classical.choose (step m), fun m hm => ?_, fun η κ hη hκ => ?_⟩
  · have := Classical.choose_spec (step m) hm; exact ⟨this.1, this.2.1⟩
  · obtain ⟨a, ha, hae⟩ := halves hη
    obtain ⟨b, hb, hbe⟩ := halves hκ
    have five : (0 : K) < natCast 5 := natCast_pos 5 (by decide)
    have hai := inv_pos ha
    obtain ⟨θ, h0, _, _, h1⟩ := exists_small hb (M := natCast 5 * a⁻¹) (le_of_lt (mul_pos _ _ five hai))
    obtain ⟨c, c0, c1, c2⟩ := exists_min h0 hb
    obtain ⟨d, d0, d1, d2⟩ := exists_min c0 ha
    obtain ⟨n0, hn⟩ := hK.2 d d0
    refine ⟨n0 + 3, fun m hm => ?_⟩
    have hm3 : 3 ≤ m := by omega
    have small : (natCast m : K)⁻¹ < d := by
      have := hn (m - 1) (by omega); dsimp only at this; rwa [show m - 1 + 1 = m by omega] at this
    have hmp : (0 : K) < natCast m := natCast_pos m (by omega)
    have u1 : a ≤ η + -(natCast m)⁻¹ := le_of_lt (pos_comb (sub_pos (lt_of_lt_of_le small d2)) (comb hae.symm (by cring)))
    have spec := (Classical.choose_spec (step m) hm3).2.2 η (pos_comb (add_pos_of_pos_of_nonneg ha (sub_nonneg u1)) (by cring))
    refine lt_of_lt_of_le spec (add_le_add (le_refl _) ?_)
    have hN : (0 : K) < natCast (T * (m * m + 1) + 1) := natCast_pos _ (by omega)
    have cnt : (natCast (1 + T * (2 * m + 2)) : K) * natCast m ≤ natCast 5 * natCast (T * (m * m + 1) + 1) := by
      rw [← natCast_mul, ← natCast_mul]; exact natCast_le (share_bound hm3 (by omega))
    have hprod := mul_pos _ _ hN ha
    have v1 : (natCast (T * (m * m + 1) + 1) * (η + -(natCast m)⁻¹))⁻¹ ≤ (natCast (T * (m * m + 1) + 1) * a : K)⁻¹ :=
      inv_le_inv hprod (mul_le_mul_left u1 (le_of_lt hN))
    have v2 := mul_le_mul_left v1 (natCast_nonneg (K := K) (1 + T * (2 * m + 2)))
    have v3 : natCast (1 + T * (2 * m + 2)) * (natCast (T * (m * m + 1) + 1) * a : K)⁻¹ ≤ natCast 5 * (natCast m)⁻¹ * a⁻¹ := ratio_bound hN hmp ha cnt
    have v4 : natCast 5 * (natCast m)⁻¹ * a⁻¹ ≤ b := by
      have := mul_le_mul_right (le_of_lt (lt_of_lt_of_le small (le_trans d1 c1))) (le_of_lt (mul_pos _ _ five hai))
      exact le_trans (le_trans (le_of_eq (by cring)) this) (le_of_lt h1)
    rw [← hbe]
    exact add_le_add (le_of_lt (lt_of_lt_of_le small (le_trans d1 c2))) (le_trans v2 (le_trans v3 v4))

end STliFT

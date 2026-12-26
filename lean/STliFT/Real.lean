import STliFT.Limit
import RelRoots.Reals

/-! The real case of the trace fraction theorem.
Author dIHlHIb. AI-assisted work without human review. -/
namespace STliFT
open RelRoots (Real)
noncomputable section

open RelRoots.CRing RelRoots.OField in
instance realField : OrderedField Real where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  lt := (· < ·)
  inv := RelRoots.Fld.inv
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  mul_add := mul_add
  zero_ne_one := Ne.symm RelRoots.Fld.one_ne
  mul_inv := RelRoots.Fld.mul_inv
  lt_irrefl := lt_irrefl
  lt_trans _ _ _ := lt_trans
  lt_total a b := by
    by_cases u : a ≤ b
    · by_cases v : b ≤ a
      · exact .inr (.inl (RelRoots.OField.le_antisymm _ _ u v))
      · exact .inl v
    · exact .inr (.inr u)
  add_lt_add_left a b c h := by
    rw [add_comm c,add_comm c]
    exact RelRoots.OField.add_lt_add h (RelRoots.OField.le_refl _)
  mul_pos _ _ := mul_pos

open CRing OrderedField

theorem cast_real (n : Nat) : (natCast n : Real) = RelRoots.CRing.nc n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natCast,RelRoots.CRing.nc,ih]

theorem real_archimedean : Archimedean Real := by
  refine ⟨fun n => inv_pos (natCast_pos _ (by omega)), fun ε h => ?_⟩
  obtain ⟨m,hm⟩ := RelRoots.OField.arch' (a := (1 : Real)) h
  refine ⟨m,fun n hn => ?_⟩
  have hp := natCast_pos (K := Real) (n+1) (by omega)
  have first : (1 : Real) < natCast m * ε := by rw [cast_real]; exact hm
  have key := lt_of_lt_of_le first (mul_le_mul_right
    (natCast_le (show m ≤ n+1 by omega)) (le_of_lt h))
  have := mul_lt_mul_left key (inv_pos hp)
  rwa [mul_one, ← mul_assoc, inv_mul (ne_of_gt hp), one_mul] at this

/-- The two omissions m+2 and m+3 work at every size, starting at m=3. -/
theorem omissions (m k : Nat) (hm : 3 ≤ m) (hk : 1 ≤ k) (hk' : k ≤ 2) :
    1 ≤ m+1+k ∧ m+1+k ≤ m*m+1 ∧ ruler m (m+1+k) = false := by
  have bound := Nat.mul_le_mul_right m hm
  refine ⟨by omega,by omega,?_⟩
  have e : (m+1+k-1) % m = k := by
    rw [show m+1+k-1 = k+m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [ruler, decide_eq_false_iff_not, e]
  omega

/-- Real trace collapse for the paper's abstract exchangeable laws.
The choices of the two omitted positions are fixed independently of the laws. -/
theorem real_trace_fraction {T : Nat} (hT : 4 ≤ T)
    (μ : (m : Nat) → Law Real (T * (m * m + 1) + 1))
    (hμ : ∀ m, 3 ≤ m → (μ m).prob (Nonvanishing (T * (m * m + 1) + 1)) = 1)
    (hE : ∀ m, 3 ≤ m → Exchangeable (μ m))
    (M : Nat → Nat) (ζ : Nat → Cx Real) (hζ : ∀ m, Unimodular (ζ m)) :
    ∃ t : Nat → Real, (∀ m, 3 ≤ m → 0 < t m ∧ t m < (natCast m)⁻¹) ∧
      ∀ η κ : Real, 0 < η → 0 < κ → ∃ m0, ∀ m, m0 ≤ m →
        1 < (μ m).prob (fun x => Beaten (halfShape (m * m + 1) T) (M m)
          (familyWindow (m * m + 1) (ruler m) (m+2) (m+3) (t m))
          (ζ m) x (η * energy (T * (m * m + 1) + 1) x)) + κ :=
  trace_fraction real_archimedean hT (· + 2) (· + 3)
    (fun m hm => omissions m 1 hm (by decide) (by decide))
    (fun m hm => omissions m 2 hm (by decide) (by decide))
    (fun _ _ => by dsimp; omega) μ hμ hE M ζ hζ

#print axioms RelRoots.Real.complete
#print axioms real_archimedean
#print axioms omissions
#print axioms real_trace_fraction
end
end STliFT

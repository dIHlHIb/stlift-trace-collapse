import STliFT.Frames
/-!
# Section 5: solving the frame equations

`Res` is the difference between the lifted signal and the starting matrix. Its autocorrelations
have positive order in `t` after division by the weights of suitable entries. The correction
`corr` has exactly these autocorrelations, and all its entries have order at least 1.
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

/-- `c` at the index `a`, zero elsewhere. -/
def pt (a : Nat) (c : Cx K) (i : Nat) : Cx K := if i = a then c else 0

theorem sum_pt {n a : Nat} (ha : a < n) (g : Nat → Cx K) (c : Cx K) :
    (sum n fun i => g i * pt a c i) = g a * c := by
  rw [sum_single ha fun i _ h => by unfold pt; rw [if_neg h, mul_zero]]
  unfold pt; rw [if_pos rfl]

theorem sum_if {R : Type} [CRing R] (n a : Nat) (F : Nat → R) :
    (sum n fun q => if q = a then F q else 0) = if a < n then F a else 0 := by
  by_cases h : a < n
  · rw [if_pos h, sum_single h fun i _ hi => if_neg hi, if_pos rfl]
  · rw [if_neg h, sum_eq_zero fun i hi => if_neg (by omega)]

theorem IsO.pt {k : Nat} {f : K → Cx K} (h : IsO k f) (a i : Nat) : IsO k fun t => pt a (f t) i := by
  unfold STliFT.pt; by_cases e : i = a
  · simp only [if_pos e]; exact h
  · simp only [if_neg e]; exact IsO.zero k

/-- The index with block `q` and position `j`. -/
def idx (L q j : Nat) : Nat := q * L + j - L

theorem at_idx {L q j : Nat} (hq : 1 ≤ q) (h1 : 1 ≤ j) (h2 : j ≤ L) : At L (idx L q j) q j := by
  have := Nat.mul_le_mul_right L hq
  unfold At idx; omega

/-- The entry `(i, i + d)` of a product of weights. -/
def coef (L T : Nat) (S : Nat → Bool) (P Q : Nat) (t : K) (r d i : Nat) : Cx K :=
  frame (halfShape L T) (familyWindow L S P Q t) r i * conj (frame (halfShape L T) (familyWindow L S P Q t) r (i + d))

theorem mul_powers (t : K) (a b : Nat) : ofReal (t ^ a) * conj (ofReal (t ^ b)) = ofReal (t ^ (a + b)) := by
  rw [conj_ofReal, ← ofReal_mul, pow_add]

theorem isO_power {k m : Nat} {c : Cx K} (h : c = 0 ∨ k ≤ m) : IsO k fun t => ofReal (t ^ m) * c := by
  rcases h with rfl | h
  · exact (IsO.zero k).congr fun t _ => mul_zero _
  · exact ((IsO.const c).pow_mul m).weaken (by omega)

theorem real_of_conj {z : Cx K} (h : z = conj z) : z = ofReal z.re := by
  have h1 : z.im = -z.im := congrArg Cx.im h
  have h2 : ((2 : Int) : K) * z.im = 0 := comb h1 (by cring)
  have h3 := STliFT.mul_cancel (cast_ne (K := K) (a := 2) (by decide)) (h2.trans (mul_zero _).symm)
  exact Cx.ext rfl h3

section
variable {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q)
  {E : Nat → Nat → Cx K} (hE : Hermitian (T * L + 1) E)
  (hd : ∀ i, fixedSet L T P Q i = true → E i i = 0)
  (ho : ∀ i j, i ≠ j → keptSet L S P Q i = true → keptSet L S P Q j = true →
    (fixedSet L T P Q i = false ∨ fixedSet L T P Q j = false) → E i j = 0)

/-- Autocorrelation of the residual in frame `r` at lag `d`. -/
def rho (L T : Nat) (S : Nat → Bool) (P Q : Nat) (E : Nat → Nat → Cx K) (r d : Nat) (t : K) : Cx K :=
  autocorr (halfShape L T) (familyWindow L S P Q t) E r d

include A ho in
theorem rho_order (r d : Nat) (h1 : 1 ≤ d) (hr : 1 ≤ r) :
    IsO 6 (rho L T S P Q E r d) ∧ (2 ≤ r → IsO 20 (rho L T S P Q E r d)) := by
  have term : ∀ i, i < T * L + 1 - d → ∀ k, (k = 6 ∨ (k = 20 ∧ 2 ≤ r)) →
      IsO k fun t => coef L T S P Q t r d i * E i (i + d) := by
    intro i hi k hk
    have a := at_self A.hop i
    have a' := at_self A.hop (i + d)
    have key : ∀ x y, ((r = blk L i ∧ x = expNew S P (loc L i)) ∨ (r = blk L i + 1 ∧ x = expOld S P Q (loc L i))) →
        ((r = blk L (i + d) ∧ y = expNew S P (loc L (i + d))) ∨ (r = blk L (i + d) + 1 ∧ y = expOld S P Q (loc L (i + d)))) →
        E i (i + d) = 0 ∨ k ≤ x + y := by
      intro x y hx hy
      by_cases h0 : E i (i + d) = 0
      · exact Or.inl h0
      · right
        have hf : (keptSet L S P Q i = false ∨ keptSet L S P Q (i + d) = false) ∨
            (fixedSet L T P Q i = true ∧ fixedSet L T P Q (i + d) = true) := by
          cases k1 : keptSet L S P Q i
          · exact Or.inl (Or.inl rfl)
          · cases k2 : keptSet L S P Q (i + d)
            · exact Or.inl (Or.inr rfl)
            · right
              cases f1 : fixedSet L T P Q i
              · exact absurd (ho i (i + d) (by omega) k1 k2 (Or.inl f1)) h0
              · cases f2 : fixedSet L T P Q (i + d)
                · exact absurd (ho i (i + d) (by omega) k1 k2 (Or.inr f2)) h0
                · exact ⟨rfl, rfl⟩
        have := pair_order A a a' (by omega) (by omega) hf hx hy
        omega
    unfold coef
    simp only [frame_at _ a r, frame_at _ a' r]
    by_cases c1 : r = blk L i
    · simp only [if_pos c1]
      by_cases c2 : r = blk L (i + d)
      · simp only [if_pos c2, mul_powers]
        exact isO_power (key _ _ (Or.inl ⟨c1, rfl⟩) (Or.inl ⟨c2, rfl⟩))
      · simp only [if_neg c2]
        by_cases c3 : r = blk L (i + d) + 1
        · simp only [if_pos c3, mul_powers]
          exact isO_power (key _ _ (Or.inl ⟨c1, rfl⟩) (Or.inr ⟨c3, rfl⟩))
        · simp only [if_neg c3]
          exact (IsO.zero k).congr fun t _ => by rw [conj_zero, mul_zero, zero_mul]
    · simp only [if_neg c1]
      by_cases c0 : r = blk L i + 1
      · simp only [if_pos c0]
        by_cases c2 : r = blk L (i + d)
        · simp only [if_pos c2, mul_powers]
          exact isO_power (key _ _ (Or.inr ⟨c0, rfl⟩) (Or.inl ⟨c2, rfl⟩))
        · simp only [if_neg c2]
          by_cases c3 : r = blk L (i + d) + 1
          · simp only [if_pos c3, mul_powers]
            exact isO_power (key _ _ (Or.inr ⟨c0, rfl⟩) (Or.inr ⟨c3, rfl⟩))
          · simp only [if_neg c3]
            exact (IsO.zero k).congr fun t _ => by rw [conj_zero, mul_zero, zero_mul]
      · simp only [if_neg c0]
        exact (IsO.zero k).congr fun t _ => by rw [zero_mul, zero_mul]
  exact ⟨IsO.sum fun i hi => term i hi 6 (Or.inl rfl), fun h2 => IsO.sum fun i hi => term i hi 20 (Or.inr ⟨rfl, h2⟩)⟩

include A ho in
/-- The lags that no pivot serves are already exact. -/
theorem rho_boundary (r d : Nat) (h1 : 1 ≤ d) (hr : r = 0 ∨ ((r = 1 ∨ r = T + 1) ∧ L ≤ d)) (t : K) :
    rho L T S P Q E r d t = 0 := by
  apply sum_eq_zero; intro i hi
  have a := at_self A.hop i
  have a' := at_self A.hop (i + d)
  have hi : i < T * L + 1 - d := hi
  have b' := a'.block_le (T := T) (by omega)
  have m := a.mono a' (by omega)
  have hT := A.blocks
  rw [frame_at t a r, frame_at t a' r]
  -- if both weights are present, the pair is `(0, L)` in frame 1
  by_cases c : (r = blk L i ∨ r = blk L i + 1) ∧ (r = blk L (i + d) ∨ r = blk L (i + d) + 1)
  · have hz : i = 0 ∧ d = L := by
      obtain ⟨u1, u2, u3⟩ := a
      obtain ⟨v1, v2, v3⟩ := a'
      generalize blk L i = q at *
      generalize blk L (i + d) = q' at *
      rcases hr with rfl | ⟨rfl | rfl, hd⟩
      · have e1 : q = 0 := by omega
        have e2 : q' = 0 := by omega
        subst e1; subst e2; omega
      · have e1 : q = 0 ∨ q = 1 := by omega
        have e2 : q' = 0 ∨ q' = 1 := by omega
        rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> omega
      · have e1 : q = T := by omega
        have e2 : q' = T := by omega
        subst e1; subst e2; omega
    obtain ⟨rfl, rfl⟩ := hz
    have z := at_zero A
    have hdL : At d (0 + d) 1 d := by unfold At; omega
    have k0 : keptSet d S P Q 0 = true := by
      cases k : keptSet d S P Q 0
      · have := ((kept_iff A z).1 k).1; rw [last_mem A] at this; cases this
      · rfl
    have k1 : keptSet d S P Q (0 + d) = true := by
      cases k : keptSet d S P Q (0 + d)
      · have := ((kept_iff A hdL).1 k).1; rw [last_mem A] at this; cases this
      · rfl
    have f1 : fixedSet d T P Q (0 + d) = false := by
      cases f : fixedSet d T P Q (0 + d)
      · rfl
      · exfalso
        rcases fixed_cases A hdL f with h | h | h
        · omega
        · have := last_mem A; rw [h, A.P_notin] at this; cases this
        · omega
    rw [ho 0 (0 + d) (by omega) k0 k1 (Or.inr f1), mul_zero]
  · by_cases c1 : r = blk L i ∨ r = blk L i + 1
    · have c2 : ¬ (r = blk L (i + d) ∨ r = blk L (i + d) + 1) := fun h => c ⟨c1, h⟩
      rw [if_neg (fun h => c2 (Or.inl h)), if_neg (fun h => c2 (Or.inr h)), conj_zero, mul_zero, zero_mul]
    · rw [if_neg (fun h => c1 (Or.inl h)), if_neg (fun h => c1 (Or.inr h)), zero_mul, zero_mul]

include A hd in
theorem rho_diag_order (r : Nat) :
    IsO 4 (rho L T S P Q E r 0) ∧ (r = T + 1 → IsO 12 (rho L T S P Q E r 0)) ∧ (r = 0 → ∀ t, rho L T S P Q E r 0 t = 0) := by
  have term : ∀ i, i < T * L + 1 → ∀ k, (k = 4 ∨ (k = 12 ∧ r = T + 1)) →
      IsO k fun t => coef L T S P Q t r 0 i * E i (i + 0) := by
    intro i hi k hk
    have a := at_self A.hop i
    unfold coef
    simp only [Nat.add_zero, frame_at _ a r]
    cases f : fixedSet L T P Q i
    · obtain ⟨o1, o2⟩ := diag_order A a hi f (r := r)
      by_cases c1 : r = blk L i
      · simp only [if_pos c1, mul_powers]
        exact isO_power (Or.inr (by have := o1 c1; omega))
      · by_cases c2 : r = blk L i + 1
        · simp only [if_neg c1, if_pos c2, mul_powers]
          exact isO_power (Or.inr (by have := o2 c2; omega))
        · simp only [if_neg c1, if_neg c2]
          exact (IsO.zero k).congr fun t _ => by rw [zero_mul, zero_mul]
    · exact (IsO.zero k).congr fun t _ => by rw [hd i f, mul_zero]
  refine ⟨IsO.sum fun i hi => term i hi 4 (Or.inl rfl), fun h => IsO.sum fun i hi => term i hi 12 (Or.inr ⟨rfl, h⟩), fun h t => ?_⟩
  subst h
  apply sum_eq_zero; intro i hi
  have a := at_self A.hop i
  have hi : i < T * L + 1 := hi
  simp only [Nat.add_zero, frame_at _ a 0]
  cases f : fixedSet L T P Q i
  · obtain ⟨o1, o2⟩ := diag_order A a hi f (r := 0)
    rw [if_neg (fun h => by have := o1 h; omega), if_neg (by omega), zero_mul, zero_mul]
  · rw [hd i f, mul_zero]

include hE in
theorem rho_real (r : Nat) (t : K) : rho L T S P Q E r 0 t = ofReal (rho L T S P Q E r 0 t).re := by
  apply real_of_conj
  unfold rho autocorr
  rw [sum_conj]
  apply sum_congr; intro i hi
  have hi : i < T * L + 1 := hi
  simp only [Nat.add_zero, conj_mul, conj_conj]
  rw [← hE i i hi hi]; cring

end
end STliFT

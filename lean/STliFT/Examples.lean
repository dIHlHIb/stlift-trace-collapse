import STliFT.Limit
/-!
# The hypotheses can be satisfied

The rational numbers are an Archimedean ordered field, `(3 + 4i)/5` has modulus one,
`{1, 2, 5, 7}`, `P = 3`, `Q = 4` is admissible for `L = 7` and every `T ≥ 4`, and
the point mass at the signal `1, 1, …, 1` is an exchangeable law with nonvanishing signals.
-/
namespace STliFT
open CRing Cx OrderedField

/-! ## Rational numbers as classes of fractions -/

structure Fraction where
  num : Int
  den : Int
  pos : 0 < den

instance : CRing Int where
  one := 1
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_one := Int.mul_one
  mul_add := Int.mul_add

instance fractionSetoid : Setoid Fraction where
  r a b := a.num * b.den = b.num * a.den
  iseqv := by
    refine ⟨fun _ => rfl, fun h => h.symm, @fun a b c h1 h2 => ?_⟩
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt b.pos)
    exact comb (R := Int) (c := a.num * b.den * c.den + b.num * c.den * a.den) (d := b.num * a.den * c.den + c.num * b.den * a.den)
      (by rw [h1, h2]) (by cring)

def Rational : Type := Quotient fractionSetoid

namespace Rational

theorem lt_congr {a b c d : Fraction} (h1 : a.num * c.den = c.num * a.den) (h2 : b.num * d.den = d.num * b.den)
    (h : a.num * b.den < b.num * a.den) : c.num * d.den < d.num * c.den := by
  have p := Int.mul_pos a.pos b.pos
  have q := Int.mul_pos c.pos d.pos
  have h3 := Int.mul_lt_mul_of_pos_right h q
  have e1 : a.num * b.den * (c.den * d.den) = c.num * d.den * (a.den * b.den) :=
    comb_mul (R := Int) (b.den * d.den) h1 (by cring)
  have e2 : b.num * a.den * (c.den * d.den) = d.num * c.den * (a.den * b.den) :=
    comb_mul (R := Int) (a.den * c.den) h2 (by cring)
  rw [e1, e2] at h3
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt p)

def less : Rational → Rational → Prop :=
  Quotient.lift₂ (fun a b => a.num * b.den < b.num * a.den) fun _ _ _ _ h1 h2 =>
    propext ⟨lt_congr h1 h2, lt_congr (Eq.symm h1) (Eq.symm h2)⟩

def add : Rational → Rational → Rational :=
  Quotient.lift₂ (fun a b => Quotient.mk _ ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.pos b.pos⟩)
    fun a b c d h1 h2 => Quotient.sound <| by
      have h1 : a.num * c.den = c.num * a.den := h1
      have h2 : b.num * d.den = d.num * b.den := h2
      show (a.num * b.den + b.num * a.den) * (c.den * d.den) = (c.num * d.den + d.num * c.den) * (a.den * b.den)
      exact comb (R := Int) (c := a.num * c.den * (b.den * d.den) + b.num * d.den * (a.den * c.den))
        (d := c.num * a.den * (b.den * d.den) + d.num * b.den * (a.den * c.den)) (by rw [h1, h2]) (by cring)

def mul : Rational → Rational → Rational :=
  Quotient.lift₂ (fun a b => Quotient.mk _ ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.pos b.pos⟩)
    fun a b c d h1 h2 => Quotient.sound <| by
      have h1 : a.num * c.den = c.num * a.den := h1
      have h2 : b.num * d.den = d.num * b.den := h2
      show (a.num * b.num) * (c.den * d.den) = (c.num * d.num) * (a.den * b.den)
      exact comb (R := Int) (c := (a.num * c.den) * (b.num * d.den)) (d := (c.num * a.den) * (d.num * b.den)) (by rw [h1, h2]) (by cring)

def neg : Rational → Rational :=
  Quotient.lift (fun a => Quotient.mk _ ⟨-a.num, a.den, a.pos⟩) fun a c h => Quotient.sound <| by
    have h : a.num * c.den = c.num * a.den := h
    show -a.num * c.den = -c.num * a.den
    exact comb_mul (R := Int) (-1) h (by cring)

/-- `1 / (n / d) = d n / n²`, and `1 / 0 = 0`. -/
def invFraction (a : Fraction) : Fraction := if h : a.num = 0 then ⟨0, 1, by decide⟩ else
  ⟨a.den * a.num, a.num * a.num, by rcases Int.lt_or_gt_of_ne h with h | h; exact Int.mul_pos_of_neg_of_neg h h; exact Int.mul_pos h h⟩

def inv : Rational → Rational :=
  Quotient.lift (fun a => Quotient.mk _ (invFraction a)) fun a c h => Quotient.sound <| by
    have h : a.num * c.den = c.num * a.den := h
    have ha := Int.ne_of_gt a.pos
    have hc := Int.ne_of_gt c.pos
    unfold invFraction
    by_cases h0 : a.num = 0
    · have h1 : c.num = 0 := by
        rw [h0, Int.zero_mul] at h
        exact (Int.mul_eq_zero.1 h.symm).resolve_right ha
      rw [dif_pos h0, dif_pos h1]; exact rfl
    · have h1 : c.num ≠ 0 := by
        intro h1; rw [h1, Int.zero_mul] at h
        exact h0 ((Int.mul_eq_zero.1 h).resolve_right hc)
      rw [dif_neg h0, dif_neg h1]
      show a.den * a.num * (c.num * c.num) = c.den * c.num * (a.num * a.num)
      exact comb_mul (R := Int) (-(a.num * c.num)) h (by cring)

/-- Reduce an equality of fractions to one of integers. -/
macro "frac" : tactic => `(tactic| (apply Quotient.sound; show (_ : Int) * _ = _ * _; dsimp only; cring))

instance : OrderedField Rational where
  zero := Quotient.mk _ ⟨0, 1, by decide⟩
  one := Quotient.mk _ ⟨1, 1, by decide⟩
  add := add
  mul := mul
  neg := neg
  inv := inv
  lt := less
  add_assoc a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; frac
  add_comm a b := by induction a using Quotient.ind; induction b using Quotient.ind; frac
  add_zero a := by induction a using Quotient.ind; frac
  add_neg a := by induction a using Quotient.ind; frac
  mul_assoc a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; frac
  mul_comm a b := by induction a using Quotient.ind; induction b using Quotient.ind; frac
  mul_one a := by induction a using Quotient.ind; frac
  mul_add a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind; frac
  zero_ne_one h := by
    have := Quotient.exact h
    have h2 : (0 : Int) * 1 = 1 * 1 := this
    revert h2; decide
  mul_inv a h := by
    induction a using Quotient.ind; rename_i a
    have h0 : a.num ≠ 0 := fun e => h (Quotient.sound (by show a.num * 1 = 0 * a.den; rw [e, Int.zero_mul, Int.zero_mul]))
    apply Quotient.sound
    show a.num * (invFraction a).num * 1 = 1 * (a.den * (invFraction a).den)
    unfold invFraction; rw [dif_neg h0]
    show a.num * (a.den * a.num) * 1 = 1 * (a.den * (a.num * a.num))
    cring
  lt_irrefl a := by induction a using Quotient.ind; exact Int.lt_irrefl _
  lt_trans a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i a b c
    intro (h1 : a.num * b.den < b.num * a.den) (h2 : b.num * c.den < c.num * b.den)
    show a.num * c.den < c.num * a.den
    have h3 := Int.mul_lt_mul_of_pos_right h1 c.pos
    have h4 := Int.mul_lt_mul_of_pos_right h2 a.pos
    rw [show b.num * c.den * a.den = b.num * a.den * c.den by cring] at h4
    have h5 := Int.lt_trans h3 h4
    rw [show a.num * b.den * c.den = a.num * c.den * b.den by cring, show c.num * b.den * a.den = c.num * a.den * b.den by cring] at h5
    exact Int.lt_of_mul_lt_mul_right h5 (Int.le_of_lt b.pos)
  lt_total a b := by
    induction a using Quotient.ind; induction b using Quotient.ind; rename_i a b
    rcases Int.lt_trichotomy (a.num * b.den) (b.num * a.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  add_lt_add_left a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i a b c
    intro (h : a.num * b.den < b.num * a.den)
    show (c.num * a.den + a.num * c.den) * (c.den * b.den) < (c.num * b.den + b.num * c.den) * (c.den * a.den)
    have h1 := Int.mul_lt_mul_of_pos_right h (Int.mul_pos c.pos c.pos)
    have e1 : (c.num * a.den + a.num * c.den) * (c.den * b.den) = a.num * b.den * (c.den * c.den) + c.num * a.den * c.den * b.den := by cring
    have e2 : (c.num * b.den + b.num * c.den) * (c.den * a.den) = b.num * a.den * (c.den * c.den) + c.num * a.den * c.den * b.den := by cring
    rw [e1, e2]; exact Int.add_lt_add_right h1 _
  mul_pos a b := by
    induction a using Quotient.ind; induction b using Quotient.ind; rename_i a b
    intro (h1 : 0 * a.den < a.num * 1) (h2 : 0 * b.den < b.num * 1)
    show 0 * (a.den * b.den) < a.num * b.num * 1
    rw [Int.zero_mul, Int.mul_one] at h1 h2 ⊢
    exact Int.mul_pos h1 h2

theorem natCast_eq (n : Nat) : (natCast n : Rational) = Quotient.mk _ ⟨n, 1, by decide⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natCast, ih]; apply Quotient.sound
    show ((n : Int) * 1 + 1 * 1) * 1 = ((n + 1 : Nat) : Int) * (1 * 1); omega

/-- The rational numbers are Archimedean. -/
theorem archimedean : Archimedean Rational := by
  refine ⟨fun n => inv_pos (natCast_pos _ (by omega)), fun ε => ?_⟩
  induction ε using Quotient.ind; rename_i e
  intro (h : 0 * e.den < e.num * 1)
  refine ⟨e.den.toNat, fun n hn => ?_⟩
  have hp := natCast_pos (K := Rational) (n + 1) (by omega)
  have key : (1 : Rational) < natCast (n + 1) * (show Rational from Quotient.mk fractionSetoid e) := by
    rw [natCast_eq]
    show 1 * (1 * e.den) < ((n + 1 : Nat) : Int) * e.num * 1
    have h1 : e.den < ((n + 1 : Nat) : Int) := by have := e.pos; omega
    have h2 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ e.num by omega) (show (0 : Int) ≤ ((n + 1 : Nat) : Int) by omega)
    omega
  have := mul_lt_mul_left key (inv_pos hp)
  rwa [mul_one, ← mul_assoc, inv_mul (ne_of_gt hp), one_mul] at this
end Rational

/-! ## The other hypotheses -/

theorem unimodular_example : Unimodular (K := Rational) ⟨((3 : Int) : Rational) * ((5 : Int) : Rational)⁻¹, ((4 : Int) : Rational) * ((5 : Int) : Rational)⁻¹⟩ := by
  have h := mul_inv ((5 : Int) : Rational) (cast_ne (by decide))
  unfold Unimodular normSq
  dsimp only
  generalize ((5 : Int) : Rational)⁻¹ = a at *
  rw [show ((3 : Int) : Rational) * a * (((3 : Int) : Rational) * a) + ((4 : Int) : Rational) * a * (((4 : Int) : Rational) * a) =
    (((5 : Int) : Rational) * a) * (((5 : Int) : Rational) * a) by cring, h, mul_one]

/-- The example `L = 7`, `S = {1, 2, 5, 7}`, `P = 3`, `Q = 4` of Section 4. -/
def ruler7 (j : Nat) : Bool := j == 1 || j == 2 || j == 5 || j == 7

theorem ruler7_admissible {T : Nat} (hT : 4 ≤ T) : Admissible 7 T ruler7 3 4 where
  hop := by decide
  blocks := hT
  sub := fun j h => by unfold ruler7 at h; simp at h; omega
  diff := by
    have : ∀ d, d < 7 → ∃ i, i < 8 ∧ ruler7 i = true ∧ ruler7 (i + d) = true := by decide
    exact fun d hd => (this d hd).elim fun i h => ⟨i, h.2⟩
  P_range := by decide
  Q_range := by decide
  P_notin := rfl
  Q_notin := rfl
  distinct := by decide
  third := ⟨6, by decide, by decide, rfl, by decide, by decide⟩

variable {K : Type} [OrderedField K]

/-- The point mass at a signal. All sets are events. -/
noncomputable def pointMass (N : Nat) (x : Nat → Cx K) : Law K N where
  Event := fun _ => True
  prob := fun A => ind (A x)
  open_event := fun _ _ => trivial
  compl_event := fun _ _ => trivial
  union_event := fun _ _ => trivial
  nonneg := fun A _ => by
    by_cases h : A x
    · rw [ind_pos h]; exact le_of_lt zero_lt_one
    · rw [ind_neg h]; exact le_refl _
  total := ind_pos trivial
  additive := fun A B _ _ h => by
    by_cases a : A x
    · rw [ind_pos (p := A x ∨ B x) (Or.inl a), ind_pos a, ind_neg (fun b => h x ⟨a, b⟩), add_zero]
    · by_cases b : B x
      · rw [ind_pos (p := A x ∨ B x) (Or.inr b), ind_neg a, ind_pos b, zero_add]
      · rw [ind_neg (p := A x ∨ B x) (fun h => h.elim a b), ind_neg a, ind_neg b, add_zero]
  increasing := fun A _ _ η hη => by
    by_cases h : ∃ n, A n x
    · obtain ⟨n, hn⟩ := h
      refine ⟨n, ?_⟩
      rw [ind_pos (p := ∃ n, A n x) ⟨n, hn⟩, ind_pos hn]
      exact pos_comb hη (by cring)
    · refine ⟨0, ?_⟩
      rw [ind_neg h, ind_neg (fun h0 => h ⟨0, h0⟩), zero_add]; exact hη

/-- The hypotheses of the two theorems of Section 6 hold for the point mass at `1, 1, …, 1`. -/
theorem pointMass_example (N : Nat) : (pointMass (K := K) N fun _ => 1).prob (Nonvanishing N) = 1 ∧
    Exchangeable (pointMass (K := K) N fun _ => 1) :=
  ⟨ind_pos fun _ _ h => zero_ne_one (congrArg Cx.re h).symm, fun _ _ _ _ => rfl⟩

end STliFT

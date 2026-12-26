import STliFT.Main
import STliFT.Real
import STliFT.Infimum

/-! Optimal trace as an infimum. Author dIHlHIb.
AI-assisted work without human review. -/
namespace STliFT
open CRing Cx OrderedField
open RelRoots (Real)

theorem trace_nonnegative {K : Type} [OrderedField K] {N : Nat}
    {Y : Nat → Nat → Cx K} (h : PosSemidef N Y) : 0 ≤ trace N Y := by
  apply sum_nonneg
  intro i hi
  let v := fun j => if j = i then (1 : Cx K) else 0
  have w := h.2 v
  unfold form at w
  have off : ∀ j, j < N → j ≠ i →
      (sum N fun k => conj (v j) * Y j k * v k) = 0 := by
    intro j _ ne
    apply sum_eq_zero
    intro k _
    simp only [v,if_neg ne,conj_zero,zero_mul]
  rw [sum_single hi off, sum_single hi (fun j _ ne => by simp only [v,if_neg ne,mul_zero])] at w
  simp only [v,if_pos rfl,conj_one,one_mul,mul_one] at w
  exact w

section
variable (s : Shape) (M : Nat) (w : Nat → Cx Real) (ζ : Cx Real) (x : Nat → Cx Real)

private theorem exists_value : ∃ v : Real, ∀ c, v < c ↔
    ∃ Y, Feasible s M w ζ x Y ∧ trace s.N Y < c := by
  let P := fun b => ∃ Y, Feasible s M w ζ x Y ∧ trace s.N Y = b
  have non (b : Real) (h : P b) : ¬ b < 0 := by
    obtain ⟨Y,hY,rfl⟩ := h
    exact not_lt_of_le (trace_nonnegative hY.1)
  obtain ⟨v,h⟩ := RelRoots.lower_cut P (fun b hb => RelRoots.OField.not_lt.mp (non b hb))
    ⟨_,outer x,(outer_feasible s M w ζ x).1,rfl⟩
    _ real_archimedean.1 real_archimedean.2
  refine ⟨v,fun c => (h c).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,⟨Y,hY,rfl⟩,lt⟩
    exact ⟨Y,hY,lt⟩
  · rintro ⟨Y,hY,lt⟩
    exact ⟨_,⟨Y,hY,rfl⟩,lt⟩

noncomputable def value : Real := Classical.choose (exists_value s M w ζ x)

theorem value_lt (c : Real) : value s M w ζ x < c ↔
    ∃ Y, Feasible s M w ζ x Y ∧ trace s.N Y < c :=
  Classical.choose_spec (exists_value s M w ζ x) c

theorem minimum_value {Y} (h : Minimizer s M w ζ x Y) :
    value s M w ζ x = trace s.N Y := by
  rcases OrderedField.lt_total (value s M w ζ x) (trace s.N Y) with lt|eq|gt
  · obtain ⟨Z,z,g⟩ := (value_lt s M w ζ x _).mp lt
    exact False.elim (not_lt_of_le (h.2 Z z) g)
  · exact eq
  · exact False.elim (OrderedField.lt_irrefl _ ((value_lt s M w ζ x _).mpr ⟨Y,h.1,gt⟩))
end

/-- Upper bounds valid on some punctured right neighborhood of zero. -/
def UpperNear (f : Real → Real) (b : Real) : Prop :=
  ∃ δ : Real, 0 < δ ∧ ∀ t, 0 < t → t < δ → f t ≤ b

/-- The greatest lower bound of all eventual upper bounds. -/
def IsLimsupRight (f : Real → Real) (l : Real) : Prop :=
  (∀ b, UpperNear f b → l ≤ b) ∧ (∀ a, (∀ b, UpperNear f b → a ≤ b) → a ≤ l)

theorem value_nonnegative (s : Shape) (M : Nat) (w : Nat → Cx Real)
    (ζ : Cx Real) (x : Nat → Cx Real) : 0 ≤ value s M w ζ x := by
  apply RelRoots.OField.not_lt.mp
  intro neg
  obtain ⟨Z,h,l⟩ := (value_lt s M w ζ x 0).mp neg
  exact not_lt_of_le (trace_nonnegative h.1) l

theorem family_limsup {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q)
    {x : Nat → Cx Real} (hx : Nonvanishing (T * L + 1) x)
    (M : Nat) (ζ : Cx Real) (hζ : Unimodular ζ) :
    ∃ l, IsLimsupRight (fun t => value (halfShape L T) M (familyWindow L S P Q t) ζ x) l ∧
      l ≤ keptEnergy L T S P Q x ∧ keptEnergy L T S P Q x < energy (T * L + 1) x := by
  let f := fun t => value (halfShape L T) M (familyWindow L S P Q t) ζ x
  let E := keptEnergy L T S P Q x
  have upper (e : Real) (he : 0 < e) : UpperNear f (E + e) := by
    obtain ⟨d,hd,g⟩ := family_beaten A hx he
    refine ⟨d,hd,fun t ht lt => ?_⟩
    obtain ⟨Y,_,_,_,feas,tr⟩ := g t ht lt M ζ hζ
    exact RelRoots.OField.le_of_lt ((value_lt _ _ _ _ _ _).mpr ⟨Y,feas,tr⟩)
  have non (b : Real) (h : UpperNear f b) : 0 ≤ b := by
    obtain ⟨d,hd,h⟩ := h
    obtain ⟨a,ha,eq⟩ := halves hd
    have ad : a < d := by
      rw [← eq]
      have k := OrderedField.add_lt_add_left _ _ a ha
      rwa [add_zero] at k
    exact RelRoots.OField.le_trans _ _ _ (value_nonnegative _ _ _ _ _) (h a ha ad)
  obtain ⟨l,g⟩ := RelRoots.lower_cut (UpperNear f) non ⟨_,upper 1 zero_lt_one⟩
    _ real_archimedean.1 real_archimedean.2
  have lb (b : Real) (hb : UpperNear f b) : l ≤ b :=
    RelRoots.OField.not_lt.mp fun lt => RelRoots.OField.lt_irrefl l ((g l).mpr ⟨b,hb,lt⟩)
  refine ⟨l,⟨lb,?_⟩,?_,keptEnergy_lt A hx⟩
  · intro a ha
    apply RelRoots.OField.not_lt.mp
    intro lt
    obtain ⟨b,hb,ba⟩ := (g a).mp lt
    exact ba (ha b hb)
  · apply RelRoots.OField.not_lt.mp
    intro el
    obtain ⟨a,ha,eq⟩ := halves (sub_pos el)
    have step : E + a < l := by
      have key := OrderedField.add_lt_add_left _ _ (E+a) ha
      rw [add_zero,add_assoc,eq,add_comm l,← add_assoc,add_neg,zero_add] at key
      exact key
    exact step (lb _ (upper a ha))

#print axioms family_limsup

/-- At every sufficiently large size there is a measurable event of
probability greater than 1−κ on which the infimum lies in [0, η E).
No measurability of the infimum itself is assumed. -/
theorem value_collapse {T : Nat} (hT : 4 ≤ T)
    (μ : (m : Nat) → Law Real (T * (m * m + 1) + 1))
    (hμ : ∀ m, 3 ≤ m → (μ m).prob (Nonvanishing (T * (m * m + 1) + 1)) = 1)
    (hE : ∀ m, 3 ≤ m → Exchangeable (μ m))
    (M : Nat → Nat) (ζ : Nat → Cx Real) (hζ : ∀ m, Unimodular (ζ m)) :
    ∃ t : Nat → Real, (∀ m, 3 ≤ m → 0 < t m ∧ t m < (natCast m)⁻¹) ∧
      ∀ η κ : Real, 0 < η → 0 < κ → ∃ m0, ∀ m, m0 ≤ m →
        ∃ A, (μ m).Event A ∧ 1 < (μ m).prob A + κ ∧ ∀ x, A x →
          let v := value (halfShape (m*m+1) T) (M m)
            (familyWindow (m*m+1) (ruler m) (m+2) (m+3) (t m)) (ζ m) x
          0 ≤ v ∧ v < η * energy (T * (m*m+1) + 1) x := by
  obtain ⟨t,small,eventual⟩ := real_trace_fraction hT μ hμ hE M ζ hζ
  refine ⟨t,small,fun η κ he hk => ?_⟩
  obtain ⟨m0,hm⟩ := eventual η κ he hk
  refine ⟨m0,fun m big => ⟨_,?_,hm m big,?_⟩⟩
  · exact (μ m).open_event _ (beaten_open _ _ _ _ ((energy_continuous _).scale he))
  · rintro x ⟨Y,_,_,_,f,g⟩
    refine ⟨?_,(value_lt _ _ _ _ _ _).mpr ⟨Y,f,g⟩⟩
    exact value_nonnegative _ _ _ _ _

#print axioms trace_nonnegative
#print axioms value_lt
#print axioms minimum_value
#print axioms value_collapse
end STliFT

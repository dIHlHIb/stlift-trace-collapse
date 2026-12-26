import STliFT.Defs
import Lean
/-!
# Equalities in commutative rings

A small tactic `cring`. It brings both sides to a normal form as polynomials with integer
coefficients. The normal form is computed by the kernel, and `Reflect.sound` is its proof.
-/
namespace STliFT

section Laws
variable {R : Type} [CRing R]
open CRing

theorem zero_add (a : R) : 0 + a = a := by rw [add_comm, add_zero]
theorem neg_add_self (a : R) : -a + a = 0 := by rw [add_comm, add_neg]
theorem one_mul (a : R) : 1 * a = a := by rw [mul_comm, mul_one]
theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have := congrArg (-a + ·) h
  simpa [← add_assoc, neg_add_self, zero_add] using this
theorem mul_zero (a : R) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← mul_add, add_zero, add_zero]
theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]
theorem eq_neg_of_add {a b : R} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a); rw [h, add_neg]
theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  apply eq_neg_of_add; rw [← add_mul, add_neg, zero_mul]
theorem neg_neg (a : R) : - -a = a := (eq_neg_of_add (neg_add_self a)).symm
theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  symm; apply eq_neg_of_add
  rw [add_assoc, ← add_assoc b, add_comm b, add_assoc (-a), add_neg, add_zero, add_neg]
theorem neg_zero : -(0 : R) = 0 := by rw [← zero_add (-(0 : R)), add_neg]
theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a, add_assoc]
theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a, mul_assoc]
theorem sub_def (a b : R) : a - b = a + -b := rfl

theorem pow_zero (a : R) : a ^ 0 = 1 := rfl
theorem pow_succ (a : R) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
theorem pow_add (a : R) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [← Nat.add_assoc, pow_succ, ih, pow_succ, mul_assoc]
theorem mul_pow (a b : R) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, mul_assoc, mul_assoc, mul_left_comm (b ^ n)]
theorem one_pow (n : Nat) : (1 : R) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, mul_one]
theorem pow_mul (a : R) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow_succ]

theorem natCast_add (m n : Nat) : (natCast (m + n) : R) = natCast m + natCast n := by
  induction n with
  | zero => rw [Nat.add_zero, natCast, add_zero]
  | succ n ih => rw [← Nat.add_assoc, natCast, ih, natCast, add_assoc]
theorem natCast_mul (m n : Nat) : (natCast (m * n) : R) = natCast m * natCast n := by
  induction n with
  | zero => rw [Nat.mul_zero, natCast, mul_zero]
  | succ n ih => rw [Nat.mul_succ, natCast_add, ih, natCast, mul_add, mul_one]

theorem cast_ofNat (n : Nat) : ((n : Int) : R) = natCast n := rfl
theorem cast_zero : ((0 : Int) : R) = 0 := rfl
theorem cast_one : ((1 : Int) : R) = 1 := zero_add 1

theorem cast_subNatNat (m n : Nat) : ((Int.subNatNat m n : Int) : R) = natCast m + -natCast n := by
  unfold Int.subNatNat
  split
  · rename_i h
    have : m = (m - n) + n := by omega
    show natCast (m - n) = _
    conv => rhs; rw [this, natCast_add, add_assoc, add_neg, add_zero]
  · rename_i k h
    show -natCast (k + 1) = _
    have : n = m + (k + 1) := by omega
    rw [this, natCast_add m, neg_add, ← add_assoc, add_neg, zero_add]

theorem cast_add (a b : Int) : ((a + b : Int) : R) = (a : R) + (b : R) := by
  cases a <;> cases b
  · exact natCast_add _ _
  · exact cast_subNatNat _ _
  · rename_i m n
    show ((Int.subNatNat n (m + 1) : Int) : R) = -natCast (m + 1) + natCast n
    rw [cast_subNatNat, add_comm]
  · rename_i m n
    show -natCast (m + n + 1 + 1) = -natCast (m + 1) + -natCast (n + 1)
    rw [← neg_add, ← natCast_add]; congr 2; omega

theorem cast_neg (a : Int) : ((-a : Int) : R) = -(a : R) := by
  apply eq_neg_of_add
  rw [← cast_add, Int.add_right_neg, cast_zero]

theorem cast_mul (a b : Int) : ((a * b : Int) : R) = (a : R) * (b : R) := by
  have key : ∀ m n : Nat, (((m : Int) * (n : Int) : Int) : R) = (m : Int) * (n : Int) := by
    intro m n; rw [← Int.ofNat_mul]; exact natCast_mul m n
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a <;> obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg b
  · exact key m n
  · rw [Int.mul_neg, cast_neg, key, cast_neg, mul_comm, ← neg_mul, mul_comm]
  · rw [Int.neg_mul, cast_neg, key, cast_neg, ← neg_mul]
  · rw [Int.neg_mul_neg, key, cast_neg, cast_neg, neg_mul, mul_comm _ (-((n : Int) : R)), neg_mul, neg_neg, mul_comm]

end Laws

namespace Reflect

inductive Expr where
  | atom (i : Nat)
  | num (z : Int)
  | one
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | pow (a : Expr) (k : Nat)

/-- Products of powers of atoms, sorted by atom. -/
abbrev Mon := List (Nat × Nat)
abbrev Poly := List (Int × Mon)

def Mon.insert (a k : Nat) : Mon → Mon
  | [] => [(a, k)]
  | (b, l) :: m =>
    if Nat.beq a b then (b, l + k) :: m
    else if Nat.blt a b then (a, k) :: (b, l) :: m
    else (b, l) :: Mon.insert a k m

def Mon.mul : Mon → Mon → Mon
  | [], n => n
  | (a, k) :: m, n => Mon.insert a k (Mon.mul m n)

def Mon.beq : Mon → Mon → Bool
  | [], [] => true
  | (a, k) :: m, (b, l) :: n => Nat.beq a b && Nat.beq k l && Mon.beq m n
  | _, _ => false

def Mon.lt : Mon → Mon → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | (a, k) :: m, (b, l) :: n =>
    if Nat.blt a b then true
    else if Nat.beq a b then
      (if Nat.blt k l then true else if Nat.beq k l then Mon.lt m n else false)
    else false

def Poly.insert (c : Int) (m : Mon) : Poly → Poly
  | [] => [(c, m)]
  | (d, n) :: p =>
    if Mon.beq m n then (if d + c = 0 then p else (d + c, n) :: p)
    else if Mon.lt m n then (c, m) :: (d, n) :: p
    else (d, n) :: Poly.insert c m p

def Poly.add : Poly → Poly → Poly
  | [], q => q
  | (c, m) :: p, q => Poly.insert c m (Poly.add p q)

def Poly.smul (c : Int) (m : Mon) : Poly → Poly
  | [] => []
  | (d, n) :: p => Poly.insert (c * d) (Mon.mul m n) (Poly.smul c m p)

def Poly.mul : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: p, q => Poly.add (Poly.smul c m q) (Poly.mul p q)

def Poly.neg : Poly → Poly
  | [] => []
  | (c, m) :: p => (-c, m) :: Poly.neg p

def Poly.pow (p : Poly) : Nat → Poly
  | 0 => [(1, [])]
  | k + 1 => Poly.mul (Poly.pow p k) p

def Expr.norm : Expr → Poly
  | .atom i => [(1, [(i, 1)])]
  | .num z => if z = 0 then [] else [(z, [])]
  | .one => [(1, [])]
  | .add a b => Poly.add a.norm b.norm
  | .mul a b => Poly.mul a.norm b.norm
  | .neg a => Poly.neg a.norm
  | .pow (.atom i) k => [(1, [(i, k)])]
  | .pow a k => Poly.pow a.norm k

section Sound
variable {R : Type} [CRing R] (c : List R)
open CRing

def get (i : Nat) : R := c.getD i 0

def Expr.eval : Expr → R
  | .atom i => get c i
  | .num z => (z : R)
  | .one => 1
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval
  | .neg a => -a.eval
  | .pow a k => a.eval ^ k

def Mon.eval : Mon → R
  | [] => 1
  | (a, k) :: m => get c a ^ k * Mon.eval m

def Poly.eval : Poly → R
  | [] => 0
  | (z, m) :: p => (z : R) * Mon.eval c m + Poly.eval p

theorem Mon.eval_insert (a k : Nat) (m : Mon) :
    Mon.eval c (Mon.insert a k m) = get c a ^ k * Mon.eval c m := by
  induction m with
  | nil => rfl
  | cons h m ih =>
    obtain ⟨b, l⟩ := h
    simp only [Mon.insert]
    split
    · rename_i h; have := Nat.eq_of_beq_eq_true h; subst this
      simp only [Mon.eval, pow_add]
      rw [mul_assoc, mul_left_comm]
    · split
      · rfl
      · simp only [Mon.eval, ih]; rw [mul_left_comm]

theorem Mon.eval_mul (m n : Mon) : Mon.eval c (Mon.mul m n) = Mon.eval c m * Mon.eval c n := by
  induction m with
  | nil => simp only [Mon.mul, Mon.eval, one_mul]
  | cons h m ih => obtain ⟨b, l⟩ := h; simp only [Mon.mul, Mon.eval, Mon.eval_insert, ih, mul_assoc]

theorem Mon.eq_of_beq : ∀ {m n : Mon}, Mon.beq m n = true → m = n
  | [], [], _ => rfl
  | (a, k) :: m, (b, l) :: n, h => by
    simp only [Mon.beq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2, Mon.eq_of_beq h.2]

theorem Poly.eval_insert (z : Int) (m : Mon) (p : Poly) :
    Poly.eval c (Poly.insert z m p) = (z : R) * Mon.eval c m + Poly.eval c p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    obtain ⟨d, n⟩ := h
    simp only [Poly.insert]
    split
    · rename_i h; have := Mon.eq_of_beq h; subst this
      split
      · rename_i h0
        simp only [Poly.eval]
        rw [← add_assoc, ← add_mul, ← cast_add, Int.add_comm, h0, cast_zero, zero_mul, zero_add]
      · simp only [Poly.eval, cast_add]
        rw [add_mul, add_comm ((d : R) * _), add_assoc]
    · split
      · rfl
      · simp only [Poly.eval, ih]; rw [add_left_comm]

theorem Poly.eval_add (p q : Poly) :
    Poly.eval c (Poly.add p q) = Poly.eval c p + Poly.eval c q := by
  induction p with
  | nil => simp only [Poly.add, Poly.eval, zero_add]
  | cons h p ih => obtain ⟨d, n⟩ := h; simp only [Poly.add, Poly.eval, Poly.eval_insert, ih, add_assoc]

theorem Poly.eval_smul (z : Int) (m : Mon) (p : Poly) :
    Poly.eval c (Poly.smul z m p) = (z : R) * Mon.eval c m * Poly.eval c p := by
  induction p with
  | nil => simp only [Poly.smul, Poly.eval, mul_zero]
  | cons h p ih =>
    obtain ⟨d, n⟩ := h
    simp only [Poly.smul, Poly.eval, Poly.eval_insert, ih, Mon.eval_mul, cast_mul, mul_add]
    congr 1
    simp only [mul_assoc]; congr 1; rw [mul_left_comm]

theorem Poly.eval_mul (p q : Poly) :
    Poly.eval c (Poly.mul p q) = Poly.eval c p * Poly.eval c q := by
  induction p with
  | nil => simp only [Poly.mul, Poly.eval, zero_mul]
  | cons h p ih =>
    obtain ⟨d, n⟩ := h
    simp only [Poly.mul, Poly.eval, Poly.eval_add, Poly.eval_smul, ih, add_mul]

theorem Poly.eval_neg (p : Poly) : Poly.eval c (Poly.neg p) = -Poly.eval c p := by
  induction p with
  | nil => simp only [Poly.neg, Poly.eval, neg_zero]
  | cons h p ih =>
    obtain ⟨d, n⟩ := h; simp only [Poly.neg, Poly.eval, ih, neg_add, cast_neg, neg_mul]

theorem Poly.eval_pow (p : Poly) (k : Nat) : Poly.eval c (Poly.pow p k) = Poly.eval c p ^ k := by
  induction k with
  | zero => simp only [Poly.pow, Poly.eval, Mon.eval, cast_one, mul_one, add_zero, pow_zero]
  | succ k ih => simp only [Poly.pow, Poly.eval_mul, ih, pow_succ]

theorem Expr.eval_norm (e : Expr) : Poly.eval c e.norm = e.eval c := by
  induction e with
  | atom i => simp only [Expr.norm, Poly.eval, Mon.eval, Expr.eval, cast_one, pow_succ, pow_zero,
      one_mul, mul_one, add_zero]
  | num z =>
    simp only [Expr.norm]; split
    · rename_i h; subst h; rfl
    · simp only [Poly.eval, Mon.eval, Expr.eval, mul_one, add_zero]
  | one => simp only [Expr.norm, Poly.eval, Mon.eval, Expr.eval, cast_one, mul_one, add_zero]
  | add a b iha ihb => simp only [Expr.norm, Expr.eval, Poly.eval_add, iha, ihb]
  | mul a b iha ihb => simp only [Expr.norm, Expr.eval, Poly.eval_mul, iha, ihb]
  | neg a ih => simp only [Expr.norm, Expr.eval, Poly.eval_neg, ih]
  | pow a k ih =>
    cases a with
    | atom i => simp only [Expr.norm, Poly.eval, Mon.eval, Expr.eval, cast_one, one_mul, mul_one, add_zero]
    | _ => simp only [Expr.norm, Expr.eval, Poly.eval_pow] at ih ⊢; rw [ih]

theorem sound (a b : Expr) (h : (Expr.norm (.add a (.neg b))).isEmpty = true) :
    a.eval c = b.eval c := by
  have h1 : Expr.norm (.add a (.neg b)) = [] := by simpa using h
  have h2 := Expr.eval_norm c (.add a (.neg b))
  rw [h1] at h2
  simp only [Poly.eval, Expr.eval] at h2
  have := eq_neg_of_add ((add_comm _ _).trans h2.symm)
  rw [this, neg_neg]

end Sound

open Lean Meta Elab Tactic

partial def reify (atoms : IO.Ref (Array Lean.Expr)) (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← instantiateMVars e
  let bin (f : Name) (a b : Lean.Expr) := do
    return mkApp2 (mkConst f) (← reify atoms a) (← reify atoms b)
  let atom : MetaM Lean.Expr := do
    let as ← atoms.get
    for i in [0:as.size] do
      if ← withReducibleAndInstances (isDefEq as[i]! e) then
        return mkApp (mkConst ``Expr.atom) (mkNatLit i)
    atoms.set (as.push e)
    return mkApp (mkConst ``Expr.atom) (mkNatLit as.size)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin ``Expr.add a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => bin ``Expr.mul a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    return mkApp2 (mkConst ``Expr.add) (← reify atoms a) (mkApp (mkConst ``Expr.neg) (← reify atoms b))
  | (``Neg.neg, #[_, _, a]) => return mkApp (mkConst ``Expr.neg) (← reify atoms a)
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
    match k.nat? with
    | some n => return mkApp2 (mkConst ``Expr.pow) (← reify atoms a) (mkRawNatLit n)
    | none => atom
  | (``OfNat.ofNat, #[_, n, _]) =>
    match n.rawNatLit? with
    | some 0 => return mkApp (mkConst ``Expr.num) (toExpr (0 : Int))
    | some 1 => return mkConst ``Expr.one
    | _ => atom
  | (``Int.cast, #[_, _, z]) =>
    match z.int? with
    | some z => return mkApp (mkConst ``Expr.num) (toExpr z)
    | none => atom
  | _ => atom

/-- Proves equalities that hold in every commutative ring. -/
elab "cring" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← Core.betaReduce (← instantiateMVars (← g.getType))
  let some (ty, a, b) := t.consumeMData.eq? | throwError "cring: not an equality"
  let inst ← synthInstance (mkApp (mkConst ``CRing) ty)
  let atoms ← IO.mkRef #[]
  let ea ← reify atoms a
  let eb ← reify atoms b
  let ctx ← mkListLit ty (← atoms.get).toList
  let e := mkApp2 (mkConst ``Expr.add) ea (mkApp (mkConst ``Expr.neg) eb)
  let c := mkApp2 (mkConst ``List.isEmpty [levelZero])
    (mkApp2 (mkConst ``Prod [levelZero, levelZero]) (mkConst ``Int) (mkConst ``Mon))
    (mkApp (mkConst ``Expr.norm) e)
  let v ← withDefault <| whnf c
  unless v.isConstOf ``true do throwError "cring: the two sides are not equal as polynomials{indentExpr t}"
  let pf := mkAppN (mkConst ``sound) #[ty, inst, ctx, ea, eb,
    mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool) (mkConst ``true)]
  g.assign pf
  replaceMainGoal []

end Reflect

section Test
variable {R : Type} [CRing R] (a b c : R)
example : (a + b) * (a - b) = a ^ 2 - b * b := by cring
example : (a + b) ^ 3 - 1 = a ^ 3 + ((3 : Int) : R) * (a * a * b + a * b ^ 2) + b ^ 3 + -1 := by cring
end Test

end STliFT

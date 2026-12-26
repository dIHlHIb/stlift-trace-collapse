/-!
# Definitions

Everything a reader needs in order to read the final statements: ordered fields,
complex numbers over an ordered field, finite sums, the short-time Fourier transform with a
zero-padded sliding window, the lifted measurements and the feasible set of the trace program.

All theorems hold for every ordered field `K`. The real numbers are one, and `Cx K` is then
the field of complex numbers. That is a standard fact and is not proved here.
-/

namespace STliFT

/-- A type with a distinguished element `1`. -/
class One (α : Type) where
  one : α

instance {α : Type} [One α] : OfNat α 1 := ⟨One.one⟩

/-- A type with a function `a ↦ a⁻¹`. -/
class Inv (α : Type) where
  inv : α → α

postfix:max "⁻¹" => Inv.inv

/-- Commutative ring with one. -/
class CRing (R : Type) extends Zero R, One R, Add R, Mul R, Neg R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + 0 = a
  add_neg : ∀ a : R, a + -a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_one : ∀ a : R, a * 1 = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c

/-- Ordered field. The usual axioms, satisfied by the real and by the rational numbers. -/
class OrderedField (K : Type) extends CRing K, Inv K, LT K where
  zero_ne_one : (0 : K) ≠ 1
  mul_inv : ∀ a : K, a ≠ 0 → a * a⁻¹ = 1
  lt_irrefl : ∀ a : K, ¬ a < a
  lt_trans : ∀ a b c : K, a < b → b < c → a < c
  lt_total : ∀ a b : K, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ a b c : K, a < b → c + a < c + b
  mul_pos : ∀ a b : K, 0 < a → 0 < b → 0 < a * b

/-- Powers with natural exponents. -/
def npow {R : Type} [One R] [Mul R] (a : R) : Nat → R
  | 0 => 1
  | n + 1 => npow a n * a

instance {R : Type} [One R] [Mul R] : HPow R Nat R := ⟨npow⟩

section Ring
variable {R : Type} [CRing R]

/-- Subtraction. -/
instance : Sub R := ⟨fun a b => a + -b⟩

/-- The multiple `n · 1`. -/
def natCast : Nat → R
  | 0 => 0
  | n + 1 => natCast n + 1

/-- Integers inside a ring. -/
def intCast : Int → R
  | Int.ofNat n => natCast n
  | Int.negSucc n => -natCast (n + 1)

instance : IntCast R := ⟨intCast⟩

end Ring

instance {K : Type} [OrderedField K] : LE K := ⟨fun a b => a < b ∨ a = b⟩

/-- `sum n f = f 0 + … + f (n - 1)`. -/
def sum {A : Type} [Zero A] [Add A] : Nat → (Nat → A) → A
  | 0, _ => 0
  | n + 1, f => sum n f + f n

/-- Complex numbers over `K`. -/
@[ext] structure Cx (K : Type) where
  re : K
  im : K

namespace Cx
variable {K : Type} [OrderedField K]

instance : Zero (Cx K) := ⟨⟨0, 0⟩⟩
instance : One (Cx K) := ⟨⟨1, 0⟩⟩
instance : Add (Cx K) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (Cx K) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Mul (Cx K) := ⟨fun a b => ⟨a.re * b.re + -(a.im * b.im), a.re * b.im + a.im * b.re⟩⟩

/-- Complex conjugate. -/
def conj (a : Cx K) : Cx K := ⟨a.re, -a.im⟩

/-- Squared modulus. -/
def normSq (a : Cx K) : K := a.re * a.re + a.im * a.im

/-- A real number as a complex number. -/
def ofReal (a : K) : Cx K := ⟨a, 0⟩

end Cx

open Cx

/-! ## Signals and matrices

Signals are functions on the natural numbers of which only the entries `0, …, N - 1` are used.
Matrices likewise. -/

section Problem
variable {K : Type} [OrderedField K]

/-- `‖x‖² = Σ |x i|²`. -/
def energy (N : Nat) (x : Nat → Cx K) : K := sum N fun i => normSq (x i)

/-- Every entry is nonzero. -/
def Nonvanishing (N : Nat) (x : Nat → Cx K) : Prop := ∀ i, i < N → x i ≠ 0

/-- The lifted signal `x x*`. -/
def outer (x : Nat → Cx K) : Nat → Nat → Cx K := fun i j => x i * conj (x j)

def trace (N : Nat) (Y : Nat → Nat → Cx K) : K := sum N fun i => (Y i i).re

def Hermitian (N : Nat) (Y : Nat → Nat → Cx K) : Prop :=
  ∀ i j, i < N → j < N → Y i j = conj (Y j i)

/-- Real part of `v* Y v`. For a Hermitian matrix the imaginary part is zero. -/
def form (N : Nat) (Y : Nat → Nat → Cx K) (v : Nat → Cx K) : K :=
  (sum N fun i => sum N fun j => conj (v i) * Y i j * v j).re

def PosSemidef (N : Nat) (Y : Nat → Nat → Cx K) : Prop :=
  Hermitian N Y ∧ ∀ v, 0 ≤ form N Y v

def PosDef (N : Nat) (Y : Nat → Nat → Cx K) : Prop :=
  Hermitian N Y ∧ ∀ v, (∃ i, i < N ∧ v i ≠ 0) → 0 < form N Y v

/-! ## Measurements -/

/-- Signal length `N`, hop `L`, window width `W`. -/
structure Shape where
  N : Nat
  L : Nat
  W : Nat

/-- Number of frames, the ceiling of `(N + W - 1) / L`. -/
def Shape.frames (s : Shape) : Nat := (s.N + s.W - 1 + (s.L - 1)) / s.L

/-- The window of frame `r` at position `i`: `w[rL - i]`, and zero where `w` is not defined. -/
def frame (s : Shape) (w : Nat → Cx K) (r i : Nat) : Cx K :=
  if i ≤ r * s.L ∧ r * s.L - i < s.W then w (r * s.L - i) else 0

/-- Short-time Fourier transform, `Σ w[rL - i] x[i] ζ^(m i)`.
For the usual transform `ζ = exp(-2πi/N)`. -/
def stft (s : Shape) (w : Nat → Cx K) (ζ : Cx K) (x : Nat → Cx K) (r m : Nat) : Cx K :=
  sum s.N fun i => frame s w r i * ζ ^ (m * i) * x i

/-- The measured intensity of a lifted signal, linear in `Y`.
At `Y = x x*` this is `|stft x|²`, see `lifted_outer`. -/
def lifted (s : Shape) (w : Nat → Cx K) (ζ : Cx K) (Y : Nat → Nat → Cx K) (r m : Nat) : Cx K :=
  sum s.N fun i => sum s.N fun j =>
    (frame s w r i * ζ ^ (m * i)) * Y i j * conj (frame s w r j * ζ ^ (m * j))

/-- `ζ` has modulus one. -/
def Unimodular (ζ : Cx K) : Prop := normSq ζ = 1

/-- `ζ` is a primitive root of unity of order `N` and has modulus one, like `exp(-2πi/N)`. -/
def Primitive (N : Nat) (ζ : Cx K) : Prop :=
  Unimodular ζ ∧ ζ ^ N = 1 ∧ ∀ k, 0 < k → k < N → ζ ^ k ≠ 1

/-- `Y` has the measured intensities of `x` in all frames and at the frequencies `1, …, M`. -/
def SameData (s : Shape) (M : Nat) (w : Nat → Cx K) (ζ : Cx K) (x : Nat → Cx K)
    (Y : Nat → Nat → Cx K) : Prop :=
  ∀ r, r < s.frames → ∀ m, 1 ≤ m → m ≤ M →
    lifted s w ζ Y r m = ofReal (normSq (stft s w ζ x r m))

/-- The feasible set of the trace program for the data of `x`. -/
def Feasible (s : Shape) (M : Nat) (w : Nat → Cx K) (ζ : Cx K) (x : Nat → Cx K)
    (Y : Nat → Nat → Cx K) : Prop :=
  PosSemidef s.N Y ∧ SameData s M w ζ x Y

/-- `Y` minimizes the trace over the feasible set for the data of `x`. -/
def Minimizer (s : Shape) (M : Nat) (w : Nat → Cx K) (ζ : Cx K) (x : Nat → Cx K)
    (Y : Nat → Nat → Cx K) : Prop :=
  Feasible s M w ζ x Y ∧ ∀ Z, Feasible s M w ζ x Z → trace s.N Y ≤ trace s.N Z

/-- Autocorrelation of `Y` in frame `r` at lag `d`. -/
def autocorr (s : Shape) (w : Nat → Cx K) (Y : Nat → Nat → Cx K) (r d : Nat) : Cx K :=
  sum (s.N - d) fun i => frame s w r i * conj (frame s w r (i + d)) * Y i (i + d)

end Problem
end STliFT

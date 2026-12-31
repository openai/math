module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Stage
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.Algebra.Polynomial.Derivative

/-! # Charter: period recipe

To unambiguously specify even which period rings we mean.
B+ (D below) is completion at ker θ; B its field of fractions.
B_cris by completing the divided-power subring, then inverting p and t;
S = B_st is the polynomial extension.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter
open Filter Topology Function

set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]

/-- Ingredients. -/
structure Recipe (b : Beaker p) where
  C : Type
  [field : NormedField C]
  [complete : CompleteSpace C]
  incl : QpBar p →+* C
  T : Type
  [tilt : CommRing T]
  val : T → ℕ → C
  ε : T
  flat : T
  ξ : WittVector p T
  Q : Type
  [laurent : CommRing Q]
  [awayAlg : Algebra (WittVector p T) Q]
  [away : IsLocalization.Away (p : WittVector p T) Q]
  F : Q →+* Q
  pd : Subring Q
  D : Type
  [plus : CommRing D]
  [base : Algebra ℚ_[p] D]
  θ : D →+* C
  t : D
  w : Q →+* D
  inB : D →ₐ[ℚ_[p]] b.B
  cris : Subalgebra ℚ_[p] b.B
  poly : Polynomial cris ≃+* b.S

attribute [instance] Recipe.field Recipe.complete Recipe.tilt Recipe.laurent
  Recipe.awayAlg Recipe.away Recipe.plus Recipe.base

namespace Recipe

variable {b : Beaker p} (r : Recipe b)

abbrev up := algebraMap (WittVector p r.T) r.Q
abbrev ofW := r.w.comp r.up
abbrev teich (x : r.T) := r.ofW (WittVector.teichmuller p x)

def Log (x z : r.D) : Prop :=
  ∀ n : ℕ, r.t ^ n ∣ z - ∑ i ∈ Finset.range n,
    -(Ring.inverse ((i+1 : ℕ) : r.D) * (1 - x) ^ (i+1))

structure DeRham : Prop where
  iso : Isometry r.incl
  dense : DenseRange r.incl

  -- T = tilt integers.
  inj : Injective r.val
  sequences (a) : a ∈ Set.range r.val ↔ ‖a 0‖ ≤ 1 ∧ ∀ i, a (i+1) ^ p = a i
  mul (x y n) : r.val (x * y) n = r.val x n * r.val y n
  add (x y n) :
    Tendsto (fun i => (r.val x (n+i) + r.val y (n+i)) ^ (p ^ i))
      atTop (𝓝 (r.val (x+y) n))
  primitive (i) : IsPrimitiveRoot (r.val r.ε i) (p ^ i)
  flat : r.val r.flat 0 = p

  -- Ainf, Q → D. Quotients Q/ξⁿ ≅ D/tⁿ.
  ainf : Injective r.ofW
  sharp (x) : r.θ (r.teich x) = r.val x 0
  integral (a) : ‖r.θ (r.ofW a)‖ ≤ 1
  kernel (a) : r.θ (r.ofW a) = 0 ↔ r.ξ ∣ a
  scalar : ∃ f : ℤ_[p] →+* WittVector p r.T,
    ∀ z, r.ofW (f z) = algebraMap ℚ_[p] r.D z
  adic (n : ℕ) (a) :
    r.t ^ n ∣ r.w a ↔ r.up r.ξ ^ n ∣ a
  approx (n : ℕ) (x) : ∃ a, r.t ^ n ∣ x - r.w a

  residue : Surjective r.θ
  uniformizer (x) : r.θ x = 0 ↔ r.t ∣ x
  complete (a : ℕ → r.D) :
    (∀ n m, n ≤ m → r.t ^ n ∣ a m - a n) → ∃! x, ∀ n : ℕ, r.t ^ n ∣ x - a n
  denom (n : ℕ) : IsUnit ((n+1 : ℕ) : r.D)
  log : r.Log (r.teich r.ε) r.t
  plus : r.inB.range = b.plus
  include_inj : Injective r.inB
  frac (x) : ∃ a b', b' ≠ 0 ∧ x * r.inB b' = r.inB a
  t : r.inB r.t = b.t
  t_ne : b.t ≠ 0
  const (z) : ∃ x, r.inB x = b.const z ∧ r.θ x = r.incl z

  stable (g x) : x ∈ b.plus → b.gal g x ∈ b.plus
  galois (g) : ∃ c : r.C →+* r.C, ∃ h : r.T →+* r.T,
    Continuous c ∧ (∀ z, c (r.incl z) = r.incl (g z)) ∧
    (∀ x i, r.val (h x) i = c (r.val x i)) ∧
    ∀ a, b.gal g (r.inB (r.ofW a)) = r.inB (r.ofW (WittVector.map h a))

/-- Element of the p-adic completion (representative). -/
def Compatible (a : ℕ → r.Q) : Prop :=
  (∀ n, a n ∈ r.pd) ∧
  ∀ n m, n ≤ m → ∃ x ∈ r.pd, a m - a n = (p:r.Q) ^ n * x

/-- Limit in B+; each finite jet uses the lattice image of Ainf. -/
def Limit (a : ℕ → r.Q) (x : r.D) : Prop :=
  ∀ d h : ℕ, ∀ᶠ n in atTop, ∃ y,
    r.t ^ d ∣ x - r.w (a n) - p ^ h * r.ofW y

abbrev constant (x : r.cris) := r.poly (Polynomial.C x)
abbrev variableX := r.poly Polynomial.X

structure Semistable : Prop where
  -- Divided-power subring; F Witt Frobenius
  factorial (n : ℕ) : IsUnit (n.factorial : r.Q)
  pd (R : Subring r.Q) :
    r.pd ≤ R ↔ (∀ a, r.up a ∈ R) ∧
      ∀ n : ℕ, Ring.inverse (n.factorial : r.Q) * r.up r.ξ ^ n ∈ R
  frobenius : ∃ h : r.T →+* r.T,
    (∀ x, h x = x ^ p) ∧ ∀ a, r.F (r.up a) = r.up (WittVector.map h a)
  stable (x) : x ∈ r.pd → r.F x ∈ r.pd

  completion (a) : r.Compatible a → ∃! x, r.Limit a x
  zero (a) : r.Compatible a →
    (r.Limit a 0 ↔ ∀ n, ∃ x ∈ r.pd, a n = p ^ n * x)
  contains : ∃ a, r.Compatible a ∧ ∃ n : ℕ, r.Limit a (p ^ n * r.t)
  crystalline (R : Subalgebra ℚ_[p] b.B) :
    r.cris ≤ R ↔ b.t⁻¹ ∈ R ∧ ∀ a, r.Compatible a → ∀ x, r.Limit a x → r.inB x ∈ R

  -- Semistable ring, operators.
  inj : Injective b.inc
  constants (x) : b.inc (r.constant x) = x
  log : ∃ x z, p * x = r.teich r.flat ∧ r.Log x z ∧ b.inc r.variableX = r.inB z
  φ (a) : r.Compatible a → ∃ x y, r.Limit a x ∧ r.Limit (r.F ∘ a) y ∧
    ∃ c : r.cris, ↑c = r.inB x ∧ b.inc (b.φ (r.constant c)) = r.inB y
  φX : b.φ r.variableX = p * r.variableX
  N (a) : b.N (r.poly a) = -r.poly (Polynomial.derivative a)
  action (g x) : b.inc (b.act g x) = b.gal g (b.inc x)

end Recipe

def Standard (b : Beaker p) : Prop :=
  ∃ r : Recipe b, r.DeRham ∧ r.Semistable

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter

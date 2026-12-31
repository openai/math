module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Ori
public import OAI.ArithmeticGeometry.Langlands.Word.Red
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.PNT.Primes
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Signal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Arithmetic packet input

Paper 8 forward exact-response calibration, coefficient API analogous to u-K1.
Time parameter `x` denotes log-frequency. Positive displacement at a prime increases
it by log p and **right-multiplies** the label by the arithmetic Frobenius `step` (or
any conjugate), consistently with Artin motion convention.
-/

@[expose] public section

open Set Filter
open scoped Topology ComplexConjugate InnerProductSpace

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticGeometry.Langlands

def Ori.shift : Ori → ℕ → ℤ
  | low => fun j ↦ -(j : ℤ)
  | high => fun j ↦ j

/-- Low rows are antilinear in the marker space; high columns linear. -/
def Ori.act : Ori → ℂ → ℂ
  | low => conj
  | high => id

namespace Packet

/-- Word exponent as a function of the geometry scale. -/
def k (M : ℕ) := M ^ 100

def ok (M : ℕ) (x : ℝ) := |x| ≤ (M : ℝ) ^ 79

def mesh (M : ℕ) (x y : ℝ) := ok M x ∧ |y - x| ≤ (M : ℝ)⁻¹

def cap (M : ℕ) : ℝ := Real.exp ((M : ℝ) ^ 82)

def shift (x : ℝ) (p : Nat.Primes) (j : ℤ) : ℝ := x + j * logPrime p

end Packet

open Packet

structure Packet where
  sig : Signal
  /-- Model number field -/
  E : Type
  [fld : Field E]
  [nf : NumberField E]
  σ : E →+* ℂ
  /-- Coefficient local field -/
  K : Type
  [normfld : NontriviallyNormedField K]
  [localfld : LocalFld K]
  [ultra : IsUltrametricDist K]
  τ : E →+* K
  /-- Wires -/
  ι : Type
  [fin : Fintype ι]
  [inh : Nonempty ι]
  /-- Label field, varying with geometry scale -/
  F : ℕ → GField
  step : (M : ℕ) → Nat.Primes → (F M).G
  /-- Low row / high column -/
  raw : (M : ℕ) → Ori → ℝ → (F M).G → ι → Word K (k M)
  /-- Scalar discrepancy of raw vs desired, at mesh representative y -/
  fac : (M : ℕ) → Ori → (x y : ℝ) → ℝ
  /-- Denominator -/
  D : ℕ → ℕ
  /-- Errors -/
  η : ℕ → ℝ
  /-- Length for aliasing -/
  l : ℕ
  /-- Dictionary rank -/
  r : Nat.Primes → ℕ
  /-- Dictionary occupations -/
  v : (p : Nat.Primes) → ℤ → EuclideanSpace ℂ (Fin (r p))
  basis : (p : Nat.Primes) → ℤ →
    Module.Basis (Fin (r p)) ℂ (EuclideanSpace ℂ (Fin (r p)))

namespace Packet

attribute [instance] fld nf normfld localfld ultra fin inh

variable (P : Packet)

abbrev G (M : ℕ) := (P.F M).G

abbrev W (M : ℕ) := Word P.K (k M)

abbrev d := Fintype.card P.ι

abbrev Idx (p : Nat.Primes) := Fin (P.r p)

abbrev V (p : Nat.Primes) := EuclideanSpace ℂ (P.Idx p)

def red (M : ℕ) (x : P.E) : P.W M := Word.red (k M) (P.τ x)

/-- A coefficient of good height and controlled denominator, optionally extra d. -/
structure Coeff (M : ℕ) (d : ℕ) (x : P.E) : Prop where
  local_int : ‖P.τ x‖ ≤ 1
  integral : IsIntegral ℤ (((P.D M * d : ℕ) : P.E) * x)
  arch (σ : P.E →+* ℂ) : ‖σ x‖ ≤ cap M

def Cross (M : ℕ) (p : Nat.Primes) (j : ℤ) : Prop :=
  ∀ (x y z : ℝ), mesh M x y → mesh M (shift x p j) z →
  ∃ c, P.Coeff M 1 c ∧
    P.σ c = P.fac M .low x y * P.fac M .high (shift x p j) z * P.sig.rho p j ∧
    ∀ (β φ : P.G M), IsConj (P.step M p) φ →
      P.raw M .low y β ⬝ᵥ P.raw M .high z (β * φ ^ j) = P.red M c

abbrev J := Fin (P.l + 1)

/-- A sparse exact alias in terms of remote pitches, one coefficient near 1 and the
others near 0 after normalization. Only #0 is special. Repetitions allowed. -/
def Alias (M : ℕ) (p : Nat.Primes) (b : Ori) : Prop :=
  ∃ (t : P.J → ℕ) (a : P.J → ℂ),
    (∀ i, 2 ≤ t i ∧ t i ≤ M) ∧
    (∀ i, ‖a i - if i = 0 then 1 else 0‖ ≤ P.η M) ∧
    ∀ (x y : ℝ) (z : P.J → ℝ),
      let j i := b.shift (t i)
      let u i := shift x p (j i)
      mesh M x y → (∀ i, mesh M (u i) (z i)) →
      ∃ (c : P.J → P.E), (∀ i, P.Coeff M ((p : ℕ) ^ M) (c i) ∧
        P.σ (c i) * P.fac M b (u i) (z i) = P.fac M b x y * a i) ∧
        ∀ (β φ : P.G M), IsConj (P.step M p) φ →
          P.raw M b y β = ∑ i, P.red M (c i) • P.raw M b (z i) (β * φ ^ j i)

def coord (p : Nat.Primes) (j i : ℤ) (t : P.Idx p) : ℂ :=
  (P.basis p j).repr (P.v p i) t

/-- In a fixed dictionary re-express the raw column at any pitch i exactly in
terms of those at the basis pitches j,...,j+r−1. Similarly rows with conjugation. -/
def Express (M : ℕ) (p : Nat.Primes) : Prop :=
  ∀ (b : Ori) (i j : ℤ) (x y : ℝ) (z : P.Idx p → ℝ),
    let u := shift x p
    mesh M (u i) y → (∀ t, mesh M (u (j + t.val)) (z t)) →
    ∃ (c : P.Idx p → P.E), (∀ t, P.Coeff M 1 (c t) ∧
      P.σ (c t) * P.fac M b (u (j + t.val)) (z t) =
        P.fac M b (u i) y * b.act (P.coord p j i t)) ∧
      ∀ (β φ : P.G M), IsConj (P.step M p) φ →
        P.raw M b y (β * φ ^ i) =
        ∑ t, P.red M (c t) • P.raw M b (z t) (β * φ ^ (j + t.val))

structure Ready (M : ℕ) : Prop where
  denom_pos : 0 < P.D M
  denom_le : ↑(P.D M) ≤ cap M
  fac_pos (b : Ori) (x y : ℝ) : 0 < P.fac M b x y
  fac_mesh (b : Ori) {x y : ℝ} (h : mesh M x y) :
    |P.fac M b x y - 1| ≤ P.η M
  repatch (b : Ori) {x y z : ℝ} (hx : ok M x) (hy : |y - x| ≤ 1) (hz : |z - x| ≤ 1) :
    ∃ c, P.Coeff M 1 c ∧ P.σ c * P.fac M b x y = P.fac M b x z ∧
      ∀ β, P.raw M b z β = P.red M c • P.raw M b y β
  first {p : Nat.Primes} (hp : p ∈ P.sig.good) : P.Cross M p 1
  self {x y : ℝ} (h : mesh M x y) :
    ∃ c, P.Coeff M 1 c ∧ P.σ c = P.fac M .low x y * P.fac M .high x y ∧
      ∀ β, P.raw M .low y β ⬝ᵥ P.raw M .high y β = P.red M c
  alias_pitch (b : Ori) {p : Nat.Primes} (hp : p ∈ P.sig.good)
    (le : logPrime p ≤ (M : ℝ) ^ 78) : P.Alias M p b

structure Valid : Prop where
  dense : DenseRange P.τ
  has_i : ∃ z, P.σ z = Complex.I
  sigValid : P.sig.Valid
  spectrum : P.sig.FiniteSpectrum
  cofin : P.sig.good ∈ cofinite
  pnt : PNT.HasPNT PNT.primes (fun p ↦ ‖P.sig.rho p 1‖ ^ 2) (P.d : ℝ)⁻¹
  rank {p : Nat.Primes} (hp : p ∈ P.sig.good) : P.r p ≤ P.d
  gram {p : Nat.Primes} (hp : p ∈ P.sig.good) (i j : ℤ) :
    ⟪P.v p i, P.v p j⟫_ℂ = P.sig.rho p (j - i)
  basis {p : Nat.Primes} (hp : p ∈ P.sig.good) (j : ℤ) (t : P.Idx p) :
    P.basis p j t = P.v p (j + t.val)
  bounded {p : Nat.Primes} (hp : p ∈ P.sig.good) :
    ∃ C, ∀ j i t, ‖P.coord p j i t‖ ≤ C
  lim : Tendsto P.η atTop (𝓝 0)
  ready : ∀ᶠ M in atTop, P.Ready M
  uniform_fac (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ M in atTop, ∀ b x y, ok M x → |y - x| ≤ δ → |P.fac M b x y - 1| ≤ ε
  dictionary {p : Nat.Primes} (hp : p ∈ P.sig.good) :
    ∀ᶠ M in atTop, (∀ j, P.Cross M p j) ∧ P.Express M p

end Packet

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

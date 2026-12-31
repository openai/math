module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frac.FracColon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Reg.Reg
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Abs

/-!
# Orders for the lift extension

Paper 3 §"Deleting the supports", eq:ideals and eq:divisortest.
An `Orders D P` packages the ideals on a given display for a profile space `P`,
including its system of supports and deletion opens. We use it also for Paper 2.
-/

@[expose] public section

noncomputable section

open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

variable {k : Type} [CommRing k]

/-- Data for the ideals indexed by support and divisor. -/
structure Orders (D : Display k) (P : Type) where
  S : Type
  [order : SemilatticeSup S]
  [empty : OrderBot S]
  support : P → S
  patch : S → D.Patch
  ideal (s : S) (p : P) : Frac (patch s)

namespace Orders

attribute [instance] order empty

variable {D : Display k} {P : Type}
variable (L : Orders D P)

/-- The divisor lives on this support. -/
def Fits (s : L.S) (p : P) : Prop := L.support p ≤ s

/-- The zero-order ideal `m`. -/
abbrev M [Zero P] (s : L.S) := L.ideal s 0

/-- The ring of sections after deletion. -/
abbrev O (s : L.S) (X : D.Test) : CommAlgCat k := Reg.O ((L.patch s).on X)

/-- Map from the test ring. -/
abbrev inc (s : L.S) (X : D.Test) : X.base.unop ⟶ L.O s X := Reg.inc _

/-- Pullback after deletion. -/
abbrev pull (s : L.S) {X Y : D.Test} (f : X ⟶ Y) : L.O s Y ⟶ L.O s X :=
  Reg.pullO (baseMap f).unop ((L.patch s).map f).ge

/-- The multiplier condition on the slice. -/
structure Bound [Zero P] (s : L.S) (p : P) (X : D.Test) (x : L.O s X) : Prop where
  fit : L.Fits s p
  mult : (L.M s).Multiplies (L.ideal s p) X (Reg.val x)

/-- A gate clearing a divisor. -/
structure Gate (s : L.S) (p : P) (X : D.Test) (g : X.base.unop) : Prop where
  fit : L.Fits s p
  mem : algebraMap _ _ g ∈ (L.ideal s p).on X
  small : PrimeSpectrum.basicOpen g ≤ (L.patch s).on X
  large : ∃ t, (L.patch t).on X ≤ PrimeSpectrum.basicOpen g

variable [AddCommGroup P] [Module ℝ P]

/-- The divisor test of eq:divisortest, one entry (error `e`, usually `ε•ρ`). -/
structure Test (s : L.S) (X : D.Test) (N : ℝ) (p e : P) (u : (L.O s X)ˣ) : Prop where
  fit : L.Fits s p
  fit_err : L.Fits s e
  pos : L.Bound s (N • (p - e)) X (u : L.O s X)
  neg : L.Bound s (N • (-p - e)) X (↑(u⁻¹) : L.O s X)

variable [Lattice P]

/-- The laws for the order ideals. -/
class Law : Prop where
  zero_fits (s : L.S) : L.Fits s 0
  add_fits {s : L.S} {p q} : L.Fits s p → L.Fits s q → L.Fits s (p + q)
  smul_fits {s : L.S} {p} (c : ℝ) : L.Fits s p → L.Fits s (c • p)
  fits_abs_le {s : L.S} {p q} : L.Fits s q → |p| ≤ |q| → L.Fits s p
  patch_bot : L.patch ⊥ = ⊤
  patch_anti : Antitone L.patch
  ideal_add {s : L.S} {p q} :
    L.Fits s p → L.Fits s q → L.ideal s (p + q) = L.ideal s p * L.ideal s q
  ideal_anti {s : L.S} {p q} :
    L.Fits s p → L.Fits s q → p ≤ q → L.ideal s q ≤ L.ideal s p
  enlarge {s t : L.S} {p} (h : s ≤ t) :
    L.Fits s p → (L.ideal s p).image (patch_anti h) * L.M t = L.ideal t p
  ordinary (s : L.S) : L.M s ≤ 1
  full {s : L.S} {p} {X : D.Test} :
    (L.patch s).on X = ⊤ → L.Fits s p → 1 ∈ (L.ideal s p).on X

/-- Gate availability. -/
def Gates : Prop :=
  ∀ (X : D.Test) (s : L.S) (p : P), L.Fits s p → 0 ≤ p → ∃ g, L.Gate s p X g

variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
variable (L' : Orders D' P')

/-- A choice of new support for transport of ideals. -/
structure Transports (F : DisplayMap D' D) (φ : P →ₗ[ℝ] P') (s : L.S) (t : L'.S) : Prop where
  fit {p} : L.Fits s p → L'.Fits t (φ p)
  patch : L'.patch t ≤ (L.patch s).restrict F
  ideal {p} (hp : L.Fits s p) :
    ((L.ideal s p).restrict F).image patch * L'.M t = L'.ideal t (φ p)

/-- The order comparison for a change of variables. -/
structure Comparable (F : DisplayMap D' D) (φ : P →ₗ[ℝ] P') : Prop where
  mono : Monotone φ
  transports (s) : ∃ t, L.Transports L' F φ s t

end Orders

/-- Map on units for an arrow of commutative algebras. -/
abbrev unitsMap {R S : CommAlgCat.{0} k} (f : R ⟶ S) : Rˣ →* Sˣ :=
  Units.map f.hom.toMonoidHom

end OAI.NumberTheory.Langlands.HeckeLFunctions

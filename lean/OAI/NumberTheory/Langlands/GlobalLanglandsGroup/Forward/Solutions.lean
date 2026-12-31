module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.X
public import OAI.NumberTheory.Langlands.SatakeEq.DetMap
public import OAI.NumberTheory.Langlands.SatakeEq.Motion
public import OAI.NumberTheory.Langlands.UCusp.Satake

/-! P6 ex:allsolutions, ex:first. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace Forward

open SatakeEq

variable [Stabilizers K] {n : ℕ}

local notation "H" => (Fin n → ZF K ι)

/-- Predicate of P6 ex:solution with Satake roots. -/
abbrev Solution (π : UCusp F n) (m : H → ℂ) : Prop :=
  IsSolution (motionPlacements K ι) (firstPowers n) π.satake m

/-- Predicate in P6 ex:first: first-trace equations at places of absolute degree one
and at-most-polynomial growth in time. -/
def FirstSolution (π : UCusp F n) (m : H → ℂ) : Prop :=
  IsSolution { motionPlacements K ι with places := degreeOne F } {1} π.satake m ∧
    ∃ (C : ℝ) (d : ℕ), ∀ g, ‖m g‖ ≤ C * (1 + ∑ i, |(g i).1.toAdd|) ^ d

variable [HasCoeff K]

structure SolutionsAt (π : UCusp F n) : Prop where
  hasVolume : ∃ w : ⋀[ℂ]^n (xRep K ι π).rep, w ≠ 0
  injective (w : ⋀[ℂ]^n (xRep K ι π).rep) (hw : w ≠ 0) :
    Function.Injective (detMap (xRep K ι π).rep w)
  image (w : ⋀[ℂ]^n (xRep K ι π).rep) (hw : w ≠ 0) (m) :
    m ∈ LinearMap.range (detMap (xRep K ι π).rep w) ↔ Solution K ι π m
  bounded (m) (h : Solution K ι π m) : ∃ C, ∀ g, ‖m g‖ ≤ C
  time (m) (h : Solution K ι π m) (g) (t : Fin n → Multiplicative ℝ) :
    m (g * fun i ↦ (t i, 1)) = m g

/-- P6 ex:allsolutions. -/
def Solutions : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n : ℕ}, 2 ≤ n → ∀ (π : UCusp F n), π.Centered → SolutionsAt K ι π

/-- P6 ex:first, reducing to ex:allsolutions. -/
def First : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n : ℕ}, 2 ≤ n → ∀ (π : UCusp F n), π.Centered →
      ∀ m, FirstSolution K ι π m ↔ Solution K ι π m

end Forward
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

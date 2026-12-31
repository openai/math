module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffDefs
public import OAI.NumberTheory.Langlands.ParamTwist
public import OAI.NumberTheory.Langlands.UnitaryDefs

/-!
# Real twists of unitary cusp forms

Data of a real norm power twist of a unitary cuspidal representation. This pair convention
is unambiguous: in classical terms the positive absolute value of the central character
on positive reals already records the exponent (at positive rank).
We don't introduce nonunitary automorphic spaces/representations separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

structure RealCusp (F : Type) [Field F] [NumberField F] (n : ℕ) where
  π : UCusp F n
  exponent : ℝ

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasCoeff K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) {n : ℕ}

/-- Extension of the coefficient convention: restrict for geometric Frobenius parameters. -/
def RealCusp.coeff (σ : RealCusp F n) : Param (ZF K ι) :=
  (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.coeff K ι σ.π).toParam.twist σ.exponent

class RealCuspCorr : Prop where
  simple {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      {n : ℕ} [NeZero n] (σ : RealCusp F n) : (σ.coeff K ι).Simple
  dim {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      {n : ℕ} [NeZero n] (σ : RealCusp F n) : (σ.coeff K ι).dim = n
  unitary {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      {n : ℕ} [NeZero n] (σ : RealCusp F n) (x : ℝ) :
      ((σ.coeff K ι).twist x).Unitary ↔ σ.exponent + x = 0
  injective {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      {n : ℕ} [NeZero n] : Function.Injective (RealCusp.coeff K ι (n := n))
  surjective {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      {n : ℕ} [NeZero n] (P : Param (ZF K ι)) (hs : P.Simple) (hd : P.dim = n) :
      ∃ σ : RealCusp F n, σ.coeff K ι = P

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

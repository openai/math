module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FunBase
public import OAI.NumberTheory.Langlands.FRep.Algebraic.Representation
public import OAI.NumberTheory.Langlands.ParamFamily.Euler

/-!
# Transfer theorems (P6)

Both editions; `Base` includes tensor induction as in revision.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open Isobar Param

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

/-- P6 fun:main, fun:base and fun:tensor-local (except multiplicities), including
intro:fun. In fact for general continuous representations of products of GL's;
`algebraic` gives inclusion of the case of algebraic representations.
Also box-product laws and the formal adjunctions (part of fun:adjunction).
-/
structure Transfer : Prop where
  main : Main
  base {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] (f : F →+* E) :
    Base f
  algebraic {J : Type} {n : J → ℕ} (r : FRep ℂ (PiGL n)) : r.Algebraic → r.IsContinuous
  box (F : Type) [Field F] [NumberField F] : Box F
  unitary {F : Type} [Field F] [NumberField F] (A : Isobar F) : A.params.Unitary
  dim {F : Type} [Field F] [NumberField F] (A : Isobar F) : A.params.CompatibleDim

/-- Global coefficient and multiplicity formulas, including multiplicities in
fun:main and fun:tensor-local; Hom-dimension formula in fun:adjunction. -/
structure TransferCoeff [HasCoeff K] : Prop where
  main : MainCoeff K
  base {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {ι : ClosureHom ℚ F} {κ : ClosureHom ℚ E} (a : MotionArc K ι κ) :
    BaseCoeff K a
  box : BoxCoeff K
  unitary {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (A : Isobar F) :
    (A.globalParam K ι).Unitary
  pairing {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (A B : Isobar F) :
    A.pairing B = (B.globalParam K ι).homDim (A.globalParam K ι)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

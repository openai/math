module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FunMain

/-! Box product (boxtimes) via tensor transfer. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open Param

namespace Isobar

def box (I J : Isobar F) : Isobar F :=
  let n := ![I.rank, J.rank]
  transfer ((piStd n 0).tensor (piStd n 1)) ![I, J]

end Isobar

namespace Fun

open Isobar

structure Box (F : Type) [Field F] [NumberField F] : Prop where
  rank (I J : Isobar F) : (I.box J).rank = I.rank * J.rank
  finite (I J : Isobar F) (v) :
    (I.box J).params.finite v = I.params.finite v * J.params.finite v
  infinite (I J : Isobar F) (v) :
    (I.box J).params.infinite v = I.params.infinite v * J.params.infinite v
  comm (I J : Isobar F) : I.box J = J.box I
  assoc (I J A : Isobar F) : (I.box J).box A = I.box (J.box A)
  add (I J A : Isobar F) : (I + J).box A = I.box A + J.box A
  zero (I : Isobar F) : box 0 I = 0
  adj (I J A : Isobar F) :
    (I.box J).pairing A = I.pairing (A.box J.dual)

def BoxCoeff [HasCoeff K] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (I J : Isobar F),
    (I.box J).HasCoefficient (I.globalParam K ι * J.globalParam K ι)

end Fun
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

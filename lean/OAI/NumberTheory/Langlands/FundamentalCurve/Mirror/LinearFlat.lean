module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SpaceLimit
public import OAI.NumberTheory.Langlands.UFrame.RankedFlat

/-! # Linearity for flattening -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Space
open scoped Ac

variable {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)}
    [Serre.Available.{0}] {C : ∀ i, J i → Ac.{0}} [∀ i j, Abel (C i j)]
    [∀ i j, Tensor (C i j)] [∀ i j, Space (C i j)] [∀ i j, SpaceTensor (C i j)]

theorem linear_flatten (P : ∀ i, ULPlan (V i) (C i))
    [∀ i, (P i).full.UnitClosed] [∀ i, (P i).full.MulClosed] [∀ i, (P i).Monoidal]
    (Q : ULPlan U (fun i => (P i).cat))
    [Q.full.UnitClosed] [Q.full.MulClosed] [Q.Monoidal]
    (S : ULPlan (U.bind V) (fun ij => C ij.1 ij.2))
    [S.full.UnitClosed] [S.full.MulClosed] [S.Monoidal] (h) :
    Linear (Q.flatten P S h) := by
  intro a X
  rw [scalar_cat Q, scalar_cat S]
  calc _
      = (Q.flatten P S h).map (Q.double P X X (fun _ _ => scalar _ a)) :=
        congrArg _ (congrArg (Q.map X X) (funext fun _ => scalar_cat ..))
    _ = _ := ULPlan.flatten_map ..

variable (U V C) [∀ i j, Measured (C i j)] [∀ i j, TensorMeasured (C i j)]

theorem linear_rankedFlat : Linear (U.rankedFlat V C) := linear_flatten _ _ _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

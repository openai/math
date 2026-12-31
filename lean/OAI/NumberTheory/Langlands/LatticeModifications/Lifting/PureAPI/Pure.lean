module

public import OAI.NumberTheory.Langlands.Law.Join
public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# A corollary of joining on pure projections

A pointwise lifting criterion against kernels is enough to section after
extension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ActionA Law

class PureAPI : Prop where
  split {A C H : Ac.{0}}
    [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
    (join : JoinPrinciple A)
    [Abel H] [Measured H]
    {S : ActionA C A} {T : ActionA H A}
    (real : T.IsRealizable)
    {R P : ModFun S T}
    (p : ModTrans R P)
    (hp : ∀ {X Y} (u : Mor X Y) (x), P.map u x = 0 →
      ∃ r, p.app X r = x ∧ R.map u r = 0) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (U : ActionA D A)
      (I : ModFun T U) (s : ModTrans (P.seq I) (R.seq I)),
      U.IsRealizable ∧ I.toAF.Scales 1 ∧
      ∀ X, s.app X ≫ₐ I.map (p.app X) = aid _

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting

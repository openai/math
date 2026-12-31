module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Linear
public import OAI.NumberTheory.Langlands.ULPlan.Tensor

/-!
# Scalar enrichment in limits

Automatic instances on `ULPlan.Seq` (write it that way rather than
`UFrame.SeqCat` for inference) and `ULPlan.cat`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Space
open scoped Ac

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
    (P : ULPlan U C) [∀ i, Space (C i)]

instance : Space P.Seq where
  scalar _ :=
    { toFun := fun a => P.seqMor _ _ (fun _ => scalar _ a)
      map_zero' := P.seqMor_ext (fun _ => map_zero (scalar _))
      map_one' := P.seqMor_ext (fun _ => map_one (scalar _))
      map_add' a b := P.seqMor_ext (fun _ => map_add (scalar _) a b)
      map_mul' a b := P.seqMor_ext (fun _ => map_mul (scalar _) a b) }
  nat a _ _ f := P.seqMor_ext (fun i => nat a ((P.eval i).map f))

theorem linear_eval (i : I) : Linear (P.eval i) := fun _ _ => rfl

section

variable [∀ i, Tensor (C i)] [P.full.UnitClosed] [P.full.MulClosed]
    [∀ i, SpaceTensor (C i)]

instance : SpaceTensor P.Seq :=
  ⟨fun X a => P.seqMor_ext (fun i => SpaceTensor.scalar_eq_t (P.eval i X) a)⟩

variable [Serre.Available.{0}] [P.Monoidal]

instance : Space P.cat := .along P.qT
instance : SpaceTensor P.cat := .along P.qT

theorem linear_q : Linear P.q := linear_along P.qT

theorem scalar_cat (a : K0) (X : P.cat) :
    scalar X a = P.map X X (fun i => scalar (X.rep i) a) :=
  (linear_q P a (P.repr X)).symm

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

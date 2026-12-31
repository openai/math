module

public import OAI.NumberTheory.Langlands.OC.Composite.CompositeData
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc
public import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize

/-!
# Relay ordinary coordinates
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

namespace Composite

variable {I : Type} {U : UFrame I} {s : I → Scale} {A : I → Base} {B : Base}
variable (p : Base.Relay U A B) (r : ∀ i, Realization (s i) (A i))
variable [Arith.PairTwistAPI]

def realization : Realization (Scale.sigma U s) B where
  toData := data p.p (exhausts_full (fun i => (r i).full) U)
  full := full p.p _
  path v a := twist_path p.p _ v a (.of_forall fun i => (r i).path v a) (p.place _ v)
  scalar {F} x := by
    rw [← p.scalar]
    let d := fun i => (r i).toData
    exact (Tablet.one p.p d).limit_eq (Tablet.one p.p d)
      (exhausts_full (fun i => (r i).full) U)
      (Mat.budget_scalar_const _ x).admissible
      (.of_forall fun i => (r i).scalar x)
      (p.p.unit.GenMor_mor p.p.unit (fun i => (A i).scalar (F.emb x)))

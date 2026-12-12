module

public import OAI.NumberTheory.Transcendence.Groups.RSys.GradeTheory
public import OAI.NumberTheory.Transcendence.Groups.RSys.IntersectionDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs

/-!
# Common hypotheses for the abstract K results

We will instantiate at the category of geometric mixed Hodge structures,
using G.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

/-- Tensor category of Hodge systems with weights, satisfying comparison
and pure reductivity. -/
structure HCategory (p : Pred qbar HT) : Prop extends Weighted p id where
  comparison ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : HSys n⦄ : p X → X.HComparison

namespace HCategory

variable {p q : Pred qbar HT} {n : Type} [DecidableEq n] [Fintype n] {X : HSys n}

theorem of_le (hp : p.HCategory) (hq : q.TensorClosed) (hle : q ≤ p) :
    q.HCategory where
  toWeighted := hp.toWeighted.of_le hq hle
  comparison _ _ _ _ hX := hp.comparison (apply_le hle hX)

theorem principal (hp : p.HCategory) (hX : p X) :
    HCategory X.Principal :=
  hp.of_le X.tensorClosed_principal (hp.toTensorClosed.principal_le hX)

theorem toGenericCategory (hp : p.HCategory) : p.GenericCategory where
  toTensorClosed := hp.toTensorClosed
  generic _ _ _ _ hX := (hp.comparison hX).generic

theorem grade [GradeTheory.{0}] (hp : p.HCategory) : p.GradeResults id :=
  hp.toWeighted.grade

theorem hasIntersection [IntersectionTheory.{0}] (hp : p.HCategory) :
    p.HasIntersection :=
  hp.toGenericCategory.hasIntersection

end HCategory

end OAI.NumberTheory.Transcendence.Groups.RSys.Pred

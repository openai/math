module

public import OAI.NumberTheory.Transcendence.Groups.RSys.GradeDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Proj
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory

/-!
# Weight-graded and unipotent radical

Interface for the theory in tensor categories of systems with good
weights, in which pure systems have reductive group (e.g. when
polarizable).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

universe u

variable {K : IntermediateField ℚ ℂ} {I : Type u}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Unipotent radical of the system group. -/
def radical (X : RSys K I n) : Subgroup X.group :=
  (unipotentRadical X.group).subgroupOf X.group

lemma mem_radical {X : RSys K I n} {g : X.group} :
    g ∈ X.radical ↔ g.val ∈ unipotentRadical X.group := Iff.rfl

namespace Pred

/-- Tensor category with good weights and reductive group in the pure case. -/
structure Weighted (p : Pred K I) (h : HT → I) : Prop extends p.TensorClosed where
  weights ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄ :
    p X → X.GoodWeights h
  reductive_pure ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄ ⦃w : ℤ⦄ :
    p X → X.PureWeight h w → Reductive X.group

/-- Relation between pure part and graded pieces
(`eq:K-radical` in paper 1). -/
structure GradeResults (p : Pred K I) (h : HT → I) : Prop where
  exists_grade ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄ :
    p X → ∃ (a : FI) (Y : RSys K I a), X.IsGrade h Y
  pure_part : TensorClosed (p.purePart h)
  radical_bot ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄ :
    p X → (X.radical = ⊥ ↔ X.Semipure h)
  ker_grade ⦃n m : Type⦄ [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    ⦃X : RSys K I n⦄ ⦃Y : RSys K I m⦄ (hX : p X) (hY : X.IsGrade h Y) :
    hY.generatedBy.proj.ker = X.radical
  inf_of_ker ⦃n m : Type⦄ [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    ⦃X : RSys K I n⦄ ⦃Y : RSys K I m⦄ (hX : p X) (hy : Y.GeneratedBy X) :
    hy.proj.ker = X.radical → X.Principal ⊓ p.purePart h = Y.Principal

variable {p q : Pred K I} {h : HT → I} {X : RSys K I n} {Y : RSys K I m}

theorem GradeResults.inf_grade (t : GradeResults p h) (hX : p X) (hY : X.IsGrade h Y) :
    X.Principal ⊓ p.purePart h = Y.Principal :=
  t.inf_of_ker hX hY.generatedBy (t.ker_grade hX hY)

theorem GradeResults.pure_grade (t : GradeResults p h) (hX : p X) (hY : X.IsGrade h Y) :
    p.purePart h Y := by
  have hy : (X.Principal ⊓ p.purePart h) Y := t.inf_grade hX hY ▸ Y.principal_self
  exact hy.2

theorem Weighted.of_le (hp : p.Weighted h) (hq : q.TensorClosed) (hle : q ≤ p) :
    q.Weighted h where
  toTensorClosed := hq
  weights _ _ _ _ hX := hp.weights (apply_le hle hX)
  reductive_pure _ _ _ _ _ hX := hp.reductive_pure (apply_le hle hX)

theorem Weighted.principal (hp : p.Weighted h) (hX : p X) :
    Weighted X.Principal h :=
  hp.of_le X.tensorClosed_principal (hp.toTensorClosed.principal_le hX)

end Pred

/-- Assembly node for the general theory. -/
class GradeTheory : Prop where
  results {K : IntermediateField ℚ ℂ} {I : Type u} {p : Pred K I} {h : HT → I} :
    p.Weighted h → p.GradeResults h

theorem Pred.Weighted.grade [GradeTheory.{u}] {p : Pred K I} {h : HT → I}
    (hp : p.Weighted h) : p.GradeResults h :=
  GradeTheory.results hp

end OAI.NumberTheory.Transcendence.Groups.RSys

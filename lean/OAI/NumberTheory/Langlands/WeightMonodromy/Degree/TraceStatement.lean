module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Bound
public import OAI.NumberTheory.Langlands.Endpoint
import OAI.NumberTheory.Langlands.RootBound

/-!
# Degree-bound supplement to `TraceIndependence`: prop:labels-field
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open FRep

/-- Same assumptions and uniform field conclusion as `TraceIndependence`, additionally
bounding the degree (even omitting the cyclotomic factor). -/
def JordanFieldBound : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    (a : TraceMember F) (E : IntermediateField ℚ (AlgClosure ℚ)) (β : ℝ),
  (a.X.ArithmeticBound a.ι E β ∨ a.X.SparseArithmeticBound a.ι E β) →
  ∃ (D : IntermediateField ℚ (AlgClosure ℚ)) (le : E ≤ D), FiniteDimensional ℚ D ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n (QpBar a.p) a.X),
      Bound a.X b (rel E D le)) ∧
    ∀ b, Tested a b → b.X.UniformJordanField b.ι D

theorem of_trace [TraceTheorem] [PNT.FrobeniusDensity] : JordanFieldBound := by
  intro F _ _ a E β h
  have recd := h.elim (RecognitionTheorem.arithmetic a.ok) (RecognitionTheorem.sparse a.ok)
  have hy : HY a.X a.ι E := ⟨a.ok, β, recd⟩
  refine ⟨_, le_dataField, dataField_finite hy, fun b => bound b hy, ?_⟩
  intro b hb
  apply uniform_dataField hy b.ok
  rcases hb with s | s
  · exact s
  · exact (RecognitionTheorem.compare a.ok b.ok recd s).sameTrace a.ok.2 b.ok.2

section Side

theorem degree_finite (E D : IntermediateField ℚ (AlgClosure ℚ)) (le : E ≤ D)
    [FiniteDimensional ℚ D] : (IntermediateField.inclusion le).toRingHom.Finite := by
  let := (IntermediateField.inclusion le).toAlgebra
  exact Module.Finite.of_restrictScalars_finite ℚ E D

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] (X : FRep (QpBar p) (AbsGal F))

theorem basis_exists : Nonempty (Module.Basis (Fin X.dim) (QpBar p) X) :=
  ⟨Module.finBasis _ _⟩

open LAG

theorem side {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n (QpBar p) X) :
    ZClosed (QpBar p) (hull X b : Set (GM.Gl n (QpBar p))) ∧
    ZClosed (QpBar p) (connected X b : Set (GM.Gl n (QpBar p))) ∧
    ZIrred (QpBar p) (connected X b : Set (GM.Gl n (QpBar p))) ∧
    Finite (comps X b) ∧
    Finite (Classes (comps X b)) ∧ 0 < Nat.card (Classes (comps X b)) ∧
    ∀ T, Torus (GM.taut (connected X b)) T →
      Finite (weights (GM.taut (connected X b)) T.subtype) ∧
      Finite (Weyl T) ∧ 0 < Nat.card (Weyl T) := by
  refine ⟨zClosed_zClosureGroup, GM.zClosed_idComp zClosed_zClosureGroup,
    GM.zIrred_idComp, inferInstance, inferInstance, Nat.card_pos, ?_⟩
  intro T t
  have := finite_weyl t.split (taut_faithful _)
  exact ⟨t.split.finite, this, Nat.card_pos⟩

end Side

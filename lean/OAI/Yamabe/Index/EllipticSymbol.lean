module

public import OAI.Yamabe.Elliptic.FirstOrderDef
public import OAI.Yamabe.Elliptic.SobolevOperatorDef
public import OAI.Analysis.Fredholm.Index

namespace OAI

public section

namespace Yamabe.Index

open Manifolds Elliptic

variable {X E V W : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A symbol that is realized by some smooth first order operator
and is pointwise bijective away from the zero section. -/
structure EllipticSymbol (P : VectorBundle X V) (Q : VectorBundle X W)
    (σ : X → (E →L[ℝ] ℝ) → V → W) : Prop where
  domainBundle_regular : P.Regular ⊤
  rangeBundle_regular : Q.Regular ⊤
  exists_op : ∃ D, FirstOrder P Q D σ
  bij (x : X) (ξ : E →L[ℝ] ℝ) : ξ ≠ 0 → Function.Bijective (σ x ξ)

/-- Integer index, defined via the Sobolev operator of some realizing
differential operator. Meaningful for elliptic symbols on finite rank
bundles over compact boundaryless smooth manifolds in dimension ≤ 4. -/
noncomputable def symbolIndex (P : VectorBundle X V) (Q : VectorBundle X W)
    (σ : X → (E →L[ℝ] ℝ) → V → W) : ℤ := by
  classical
  exact if h : EllipticSymbol P Q σ then
    (sobolevOperator 16 P Q (Classical.choose h.exists_op)).index
  else 0

theorem EllipticSymbol.exists_realizer_index
    {P : VectorBundle X V} {Q : VectorBundle X W} {σ : X → (E →L[ℝ] ℝ) → V → W} (h : EllipticSymbol P Q σ) :
    ∃ D, FirstOrder P Q D σ ∧ symbolIndex P Q σ = (sobolevOperator 16 P Q D).index := by
  refine ⟨Classical.choose h.exists_op, Classical.choose_spec h.exists_op, ?_⟩
  rw [symbolIndex, dite_eq_left h]

end Yamabe.Index

end

end OAI

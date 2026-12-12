module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SignReversal
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Coordinates

/-!
# Helper: real matrix action on families (*Arithmetic estimates*)

Modeled on Grid.Real (conjugation).
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Matrix
open scoped MatrixGroups

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [StateSpace.ActBlockLaw] {t : Therm}
variable {I : Type}

lemma act_cfamily [Fintype I] [DecidableEq I] (x : I → ComplexState A t Unit)
    {g : Matrix (I × Bool) (I × Bool) ℝ}
    (m : I → Matrix (Unit × Bool) (Unit × Bool) ℝ)
    (hm : ∀ i, (m i).det ≠ 0)
    (hg : ∀ i j p q, g (i,p) (j,q) = if i = j then m i ((),p) ((),q) else 0) :
    (StateSpace.cfamily x).act g = StateSpace.cfamily (fun i => (x i).act (m i)) := by
  let b := (blockDiagonal m).submatrix Prod.swap Prod.swap
  let e := (Equiv.prodAssoc I Unit Bool).symm
  let f := (Equiv.prodPUnit I).prodCongr (Equiv.refl Bool)
  have eq : Matrix.reindex f f (Matrix.reindex e e b) = g := by
    ext ⟨i,p⟩ ⟨j,q⟩
    rw [hg]
    exact blockDiagonal_apply m (((), p), i) (((), q), j)
  have hb : b.det ≠ 0 := by
    change ((blockDiagonal m).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)).det ≠ 0
    rw [det_submatrix_equiv_self, det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hm i)
  have he : (Matrix.reindex e e b).det ≠ 0 := by simpa using hb
  simp only [StateSpace.cfamily, StateSpace.creindex, StateSpace.cpile]
  rw [← eq, StateSpace.act_reindex he, StateSpace.act_reindex hb, StateSpace.act_pile hm]

lemma scene_cfamily [Finite I] (x : I → ComplexState A t Unit) (g : SL(2,ℝ)) :
    (StateSpace.cfamily x).act (scene I g) = StateSpace.cfamily (fun i => (x i).act (scene Unit g)) := by
  classical
  let := Fintype.ofFinite I
  refine act_cfamily x (fun _ => _) (by simp) ?_
  intro i j p q
  simp [scene_apply]

omit [StateSpace.ActBlockLaw] in
lemma cfamily_const_label [StateSpace.LabelBlockLaw] [Fintype I] [DecidableEq I]
    {x : ComplexState A t Unit} (hx : x.Maxwell) {g : Matrix I I ℂ} (hg : star g * g = 1) :
    (StateSpace.cfamily fun _ => x).label g = StateSpace.cfamily fun _ => x := by
  let e := Equiv.prodPUnit I
  have eq : Matrix.reindex e e (mixMatrix Unit g) = g := by
    ext i j; simp [Matrix.reindex_apply, e, mixMatrix]
  have det : (mixMatrix Unit g).det ≠ 0 := by
    rw [← Matrix.det_reindex_self e, eq]
    have : (star g).det * g.det ≠ 0 := by rw [← det_mul, hg, det_one]; exact one_ne_zero
    exact right_ne_zero_of_mul this
  change ((x.cpower I).creindex e).label g = _
  rw [← eq, StateSpace.label_creindex det, hx _ hg]
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

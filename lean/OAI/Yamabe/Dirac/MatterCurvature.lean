module
public import OAI.Yamabe.Dirac.Weitzenbock
public import OAI.Yamabe.Dirac.Matter
public import OAI.Yamabe.Monopole.SpinGaugeLie
public import OAI.Yamabe.Monopole.SpinorLift
public import OAI.Yamabe.Monopole.SpinorAct
import OAI.Yamabe.Monopole.SpinInfinitesimal
import OAI.Yamabe.Monopole.ChiralActionLie
import OAI.Yamabe.Monopole.SpinorLiftLie
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Alternating.Basic

namespace OAI

/-!
# Spinor spin curvature
-/

public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Monopole ContinuousLinearMap

variable
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type} [TopologicalSpace X] [Space X] [Model X F]
  [RegularModel X ⊤]

private abbrev wPos : Lie SO4 →L[ℝ] Spinor →L[ℝ] Spinor :=
  Spinor.spin.dLie ∘L fst ℝ ImaginaryQuaternion ImaginaryQuaternion

private lemma wPos_eq (X : Lie SO4) (a : Spinor) :
    wPos X a = (4 : ℝ)⁻¹ • ∑ i, ∑ j,
      ⟪SO4.gl.dLie X (E4.basis i), E4.basis j⟫ •
        Spinor.cliff' (E4.basis i) (Spinor.cliff (E4.basis j) a) := by
  change Spinor.spin.dLie X.1 a = _
  rw [Spinor.dLie_spin, SO4.positive_eq_sum X]
  simp only [map_smul, map_sum, smul_apply, sum_apply, ← Spinor.scalar_mul, Spinor.cliff_apply,
    Spinor.cliff'_apply, map_neg, neg_apply, smul_neg, Finset.sum_neg_distrib, neg_div, one_div, neg_smul]

private lemma dLie_pos :
    SpinGaugeGroup.pos.dLie = (wPos ∘L SpinGaugeGroup.rot.dLie) + (Spinor.act ∘L SpinGaugeGroup.adj.dLie) := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  simp only [SpinGaugeGroup.dLie_pos, add_apply, wPos, comp_apply,
    SpinGaugeGroup.dLie_rot, SpinGaugeGroup.dLie_adj]
  rw [← Spinor.dLie_spin]
  rfl

private abbrev wNeg : Lie SO4 →L[ℝ] Spinor →L[ℝ] Spinor :=
  Spinor.spin.dLie ∘L snd ℝ ImaginaryQuaternion ImaginaryQuaternion

private lemma wNeg_eq (X : Lie SO4) (a : Spinor) :
    wNeg X a = (4 : ℝ)⁻¹ • ∑ i, ∑ j,
      ⟪SO4.gl.dLie X (E4.basis i), E4.basis j⟫ •
        Spinor.cliff (E4.basis i) (Spinor.cliff' (E4.basis j) a) := by
  change Spinor.spin.dLie X.2 a = _
  rw [Spinor.dLie_spin, SO4.negative_eq_sum X]
  simp only [map_smul, map_sum, smul_apply, sum_apply, ← Spinor.scalar_mul, Spinor.cliff_apply,
    Spinor.cliff'_apply, map_neg, neg_apply, smul_neg, Finset.sum_neg_distrib, neg_div, one_div, neg_smul]

private lemma dLie_neg :
    SpinGaugeGroup.neg.dLie = (wNeg ∘L SpinGaugeGroup.rot.dLie) + (Spinor.act ∘L SpinGaugeGroup.adj.dLie) := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  simp only [SpinGaugeGroup.dLie_neg, add_apply, wNeg, comp_apply,
    SpinGaugeGroup.dLie_rot, SpinGaugeGroup.dLie_adj]
  rw [← Spinor.dLie_spin]
  rfl

/-- Spin-positive Lichnerowicz contraction. Global version. -/
theorem spin_lichnerowicz
    {P : Bundle X SO4} {θ : Solder X E4} {α : Connection X SO4}
    (hP : P.Regular ⊤)
    (hθ : Solder.Regular (P.push SO4.gl) ⊤ θ)
    (hα : P.SmoothConnection ⊤ α)
    (hlc : LeviCivitaCompatible SO4.gl θ P α) (x : X) (v : Spinor) :
    curvatureTerm (V := ImaginaryQuaternion) Spinor.cliff Spinor.cliff' Spinor.spin.dLie
      (Alternating.map (fst ℝ ImaginaryQuaternion ImaginaryQuaternion) (Alternating.pull (θ x).inverse (P.curvature α x))) v =
      (θ.metric.scalar x / 4) • v := by
  have ht : Solder.RegularWithin (P.push SO4.gl) 2 θ univ x :=
    ⟨Bundle.SmoothSectionWithin.of_le (hθ x).1 le_top, (hθ x).2⟩
  rw [curvatureTerm_map]
  exact lichnerowicz (rot := SO4.gl) (by simp)
    Spinor.cliff'_cliff Spinor.cliff_cliff' (mem_univ x) uniqueDiffOnLeaves_univ
    (Bundle.RegularWithin.of_le (hP x) le_top) ht (Bundle.SmoothConnectionWithin.of_le (hα x) le_top) (.of_forall hlc)
    wPos E4.basis wPos_eq v

/-- Split matter curvature according to the Lie algebra factors. -/
theorem matter_curvatureTerm (F : Alternating E4 (Lie SpinGaugeGroup) 2) :
    spinorCliffordPair.curvatureTerm F =
      curvatureTerm (V := ImaginaryQuaternion) Spinor.cliff Spinor.cliff' Spinor.spin.dLie
        (Alternating.map (fst ℝ ImaginaryQuaternion ImaginaryQuaternion) (Alternating.map SpinGaugeGroup.rot.dLie F)) +
      curvatureTerm Spinor.cliff Spinor.cliff' Spinor.act
        (Alternating.map SpinGaugeGroup.adj.dLie F) := by
  change curvatureTerm Spinor.cliff Spinor.cliff' SpinGaugeGroup.pos.dLie F = _
  rw [dLie_pos, curvatureTerm_add, add_apply, curvatureTerm_map, curvatureTerm_map, curvatureTerm_map]

/-- Spinor curvature, scalar case (flat gauge part), both chiralities. -/
theorem matter_lichnerowicz
    {B : Bundle X SpinGaugeGroup} {θ : Solder X E4} {A : Connection X SpinGaugeGroup}
    (hB : B.Regular ⊤)
    (hθ : Solder.Regular (B.push SpinGaugeGroup.rotRep) ⊤ θ)
    (hA : B.SmoothConnection ⊤ A)
    (hlc : LeviCivitaCompatible SpinGaugeGroup.rotRep θ B A) (x : X)
    (hz : (B.push SpinGaugeGroup.adj).curvature (Connection.push SpinGaugeGroup.adj A) x = 0) (v : Spinor) :
    spinorCliffordPair.curvatureTerm (Alternating.pull (θ x).inverse (B.curvature A x)) v =
      (θ.metric.scalar x / 4) • v ∧
    spinorCliffordPair.flip.curvatureTerm (Alternating.pull (θ x).inverse (B.curvature A x)) v =
      (θ.metric.scalar x / 4) • v := by
  have ht : Solder.RegularWithin (B.push SpinGaugeGroup.rotRep) 2 θ univ x :=
    ⟨Bundle.SmoothSectionWithin.of_le (hθ x).1 le_top, (hθ x).2⟩
  have hb : B.RegularWithin 2 univ x := Bundle.RegularWithin.of_le (hB x) le_top
  have ha : B.SmoothConnectionWithin 1 A univ x := Bundle.SmoothConnectionWithin.of_le (hA x) le_top
  have hz' : Alternating.map SpinGaugeGroup.adj.dLie (Alternating.pull (θ x).inverse (B.curvature A x)) = 0 := by
    unfold Bundle.curvature at *
    rw [← Alternating.pull_map, ← Bundle.curvatureWithin_push _ (mem_univ _) uniqueDiffOnLeaves_univ hb ha, hz, Alternating.pull_zero]
  constructor
  · change curvatureTerm Spinor.cliff Spinor.cliff' SpinGaugeGroup.pos.dLie _ v = _
    rw [dLie_pos, curvatureTerm_add, add_apply, ← curvatureTerm_map (w := Spinor.act),
      hz', map_zero, add_zero]
    refine lichnerowicz spinorCliffordPair.sym.orth Spinor.cliff'_cliff Spinor.cliff_cliff'
      (mem_univ x) uniqueDiffOnLeaves_univ hb ht ha (.of_forall hlc) _ E4.basis ?_ v
    rw [SpinGaugeGroup.rotRep, SmoothGroupHom.dLie_comp]
    exact fun _ ↦ wPos_eq _
  · change curvatureTerm Spinor.cliff' Spinor.cliff SpinGaugeGroup.neg.dLie _ v = _
    rw [dLie_neg, curvatureTerm_add, add_apply, ← curvatureTerm_map (w := Spinor.act),
      hz', map_zero, add_zero]
    refine lichnerowicz spinorCliffordPair.sym.orth Spinor.cliff_cliff' Spinor.cliff'_cliff
      (mem_univ x) uniqueDiffOnLeaves_univ hb ht ha (.of_forall hlc) _ E4.basis ?_ v
    rw [SpinGaugeGroup.rotRep, SmoothGroupHom.dLie_comp]
    exact fun _ ↦ wNeg_eq _

end Yamabe.Dirac

end
end
end OAI

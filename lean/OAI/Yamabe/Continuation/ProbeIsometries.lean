module
public import OAI.Yamabe.Continuation.ProbeRepresentation
public import OAI.Yamabe.Monopole.PrescriptionPullbackDef
import OAI.Yamabe.Monopole.DualityActionLaws
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
# Auxiliary representations: isometries and smooth tuples
-/

public section

namespace Yamabe.Continuation.ResolventProbe
open Manifolds Monopole Filter

variable {ι : Type} [Fintype ι]

theorem tri_uRep (g : SpinGaugeGroup) (u : AuxiliaryFiber) :
    AuxiliaryFiber.tri (uRep g u) = SpinGaugeGroup.pos g (AuxiliaryFiber.tri u) := by
  rw [AuxiliaryFiber.tri_apply, AuxiliaryFiber.tri_apply, pos_uRep, SpinGaugeGroup.tri_pos]

theorem norm_uRep (g : SpinGaugeGroup) (u : AuxiliaryFiber) :
    ‖uRep g u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [AuxiliaryFiber.norm_sq, AuxiliaryFiber.norm_sq, ad_uRep, pos_uRep, SpinGaugeGroup.norm_pos, SpinGaugeGroup.norm_adGauge]

theorem norm_manyRep (g : SpinGaugeGroup) (u : ProbeTuple ι) :
    ‖manyRep ι g u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ProbeTuple.norm_sq, ProbeTuple.norm_sq]
  simp only [manyRep_apply, norm_uRep]

theorem norm_inRep (g : SpinGaugeGroup) (v : InputFiber) :
    ‖inRep g v‖ = ‖v‖ := by
  simp only [Prod.norm_def, inRep_apply, SpinGaugeGroup.norm_selfDual, SpinGaugeGroup.norm_pos]

theorem norm_finishRep (g : SpinGaugeGroup) (v : Spinor × ProbeTuple ι) :
    ‖finishRep ι g v‖ = ‖v‖ := by
  simp only [Prod.norm_def, finishRep_apply, SpinGaugeGroup.norm_pos, norm_manyRep]

theorem manyRep_symm_apply (g : SpinGaugeGroup) (u : ProbeTuple ι) (i : ι) :
    (manyRep ι g).symm u i = (uRep g).symm (u i) := by
  apply (uRep g).injective
  rw [← manyRep_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

variable {X V : Type} [TopologicalSpace X] [Space X] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {n : ℕ∞} {s : Set X} {x : X}

theorem smoothWithin_many {u : X → ProbeTuple ι} :
    SmoothWithin n u s x ↔ ∀ i, SmoothWithin n (fun z => u z i) s x := by
  constructor
  · intro h i
    have hp : Smooth n (ProbeTuple.proj i) := Smooth.of_contDiff (ProbeTuple.proj i).contDiff
    simpa only [Function.comp_def, ProbeTuple.proj_apply] using hp.comp_smoothWithin h
  · intro h
    have he : Smooth n (ProbeTuple.equiv (ι := ι)).symm := Smooth.of_contDiff (ProbeTuple.equiv (ι := ι)).symm.contDiff
    simpa only [Function.comp_def, ProbeTuple.equiv_symm_apply, ProbeTuple.mk_eta] using
      he.comp_smoothWithin (SmoothWithin.pi (g := fun z i => u z i) h)

theorem smoothSection_many {B : Bundle X SpinGaugeGroup} {u : X → ProbeTuple ι} :
    (B.push (manyRep ι)).SmoothSection n u ↔ ∀ i, (B.push uRep).SmoothSection n (fun z => u z i) := by
  simp only [Bundle.SmoothSection, Bundle.SmoothSectionAt, Bundle.SmoothSectionWithin, smoothWithin_many, Bundle.frame_push, manyRep_symm_apply]
  exact forall_comm

theorem nw_many {P : VectorBundle X V} {B : Bundle X SpinGaugeGroup} {f : X → V → ProbeTuple ι} :
    P.SmoothFiberMapWithin (B.push (manyRep ι)) n f s x ↔
    ∀ i, P.SmoothFiberMapWithin (B.push uRep) n (fun z v => f z v i) s x := by
  simp only [Bundle.SmoothFiberMapWithin, smoothWithin_many]
  unfold Bundle.inFrames
  simp only [Bundle.frame_push, manyRep_symm_apply]
  rw [← eventually_all]
  apply eventually_congr
  exact Eventually.of_forall (fun _ => forall_comm)

theorem goodOn_many {P : Bundle X SO4} {ρ : SpinGaugeGroup →G (V ≃L[ℝ] V)}
    {f : X → V → ProbeTuple ι} :
    Prescription.SmoothEquivariantOn P ρ (manyRep ι) f s ↔
    ∀ i, Prescription.SmoothEquivariantOn P ρ uRep (fun z v => f z v i) s := by
  constructor
  · intro h i
    refine ⟨fun z hz g v => ?_, fun z hz => nw_many.mp (h.smooth z hz) i⟩
    rw [h.eqv z hz g v, manyRep_apply]
  · intro h
    refine ⟨fun z hz g v => ?_, fun z hz => nw_many.mpr (fun i => (h i).smooth z hz)⟩
    refine ProbeTuple.ext fun i => ?_
    rw [manyRep_apply]
    exact (h i).eqv z hz g v

end Yamabe.Continuation.ResolventProbe

end

end OAI

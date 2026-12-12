module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPSpec
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PPeriodCross
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof

/-!
# Full realization theory (basic layer)

Assembly node `SysTheory`, collecting the basic cohomology package
`RealizationKit` and `SysFacts pp` whenever `pp.Spec`.
-/

public section

open Matrix AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Cell Groups Deep Arith.Local

class SysTheory : Prop extends RealizationKit where
  facts (pp : PP) [pp.Spec] : SysFacts pp

attribute [instance] SysTheory.facts

variable [RealizationKit]

private lemma gm_pad (pp : PP) [pp.Spec]
    (s : ℚ →+* ℂ) (p : Nat.Primes) (ι : qbar →+* Qpbar p) :
    (Gm.frames s).pPeriod pp p ι = (tatePad p ι)⁻¹ := by
  let u := algebraMap ℚ (Qpbar p)
  have hu : (pEmbedAlg p ι).comp u = s := Subsingleton.elim ..
  refine inv_eq_iff_eq_inv.mp (Units.ext (((Gm.frames s).expresses_pPeriod pp (Gm.along u) hu).inv.unique
    ?_ ((((Gm.frames s).b.formsBasis.map_bc ((Gm.isCart_along u).isBC_etLift ..)).map_bc
      (IsBC.tensor ..)).linearIndependent)))
  have hc (x) : (Sp.pt (pEmbedAlg p ι)).toRingHom (ι x) = x := by
    rw [Sp.toRingHom_pt]; exact pEmbedAlg_ι p ι x
  have hd : (Gm.along u).pullD 1 (Gm.dlogD ℚ) = Gm.dlogD _ := Gm.bc_dlogD u
  constructor
  rintro ⟨⟩
  rw [Fintype.sum_unique, ← show () = (default : Unit) from rfl,
    tatePad_val, Gm.frames_b, Gm.etLift_eq_kummerQ ι _ _ hc, Gm.frames_d, hd,
    PP.full, pp.tate ι, tensorCoeff_tmul, map_neg, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [AlgHom.restrictScalars_apply, BD.inc_t, Gm.kummerQ, ATower.toRat, TensorProduct.mk_apply]

private lemma gm_sys (pp : PP) [pp.Spec] (s : ℚ →+* ℂ) :
    (Gm.frames s).sys pp ⊥ = tateSys.dual := by
  have arch := gm_frames_arch ⊥ s
  have hP := congrArg RSys.P arch
  have hT := congrArg RSys.T arch
  refine RSys.sys_ext hP (fun x => congrFun hT x) ?_ ?_
  · intro p σ
    rw [Frames.sys_rho, RSys.dual_rho, glDual_unit, Gm.frames_b]
    apply gl1.injective
    rw [map_inv]
    apply Units.ext
    rw [gl1_val, Units.val_inv_eq_inv_val, gl1_val, tateSys_rho_apply]
    let : EtTate := EtTate.assemblyStep
    apply etTransC_Gm p .rat .rat
    intro x
    exact (mem_GK _).mp σ.2 _ ((LandsIn.rat (s := s)).mem x)
  · intro p ι
    rw [Frames.sys_pp, Frames.pPeriodC, gm_pad, RSys.dual_pp, glDual_unit, tateSys_pp, map_inv]

theorem SysTheory.assemblyStep : SysTheory where
  facts pp _ := { pad_natural := FrameOp.pad_natural pp,
                  gm := gm_sys pp _ }

end OAI.NumberTheory.Transcendence.MumfordTate

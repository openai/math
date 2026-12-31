module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PhaseTheorem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Slot.SlotProof

/-!
# Proofs from jets and visibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable [SetupAPI] [KernelAPI] [MotionAPI] [SpecializationAPI]

theorem phase : PhaseTheorem := by
  intro R _ P L t G _ _ _ _ _ _ _ _ l M full hp
  have h := hp.jetSetup
  have a := h.good.sample.action
  refine ⟨fun _ => a.D_mem, fun _ _ _ => a.D_eval ..,
    Slot.theorem_slot (h.specializationLaws full) h.tape h.label,?_,?_⟩
  · intro X x hx
    have eq : (fun z => M.D.eval z x) = fun z => M.sample.act (R.ofN X) z x :=
      funext fun _ => a.D_eval ..
    rw [eq]
    exact phase_estimate hp full ((a.D_mem x).mp hx)
  · intro p mem e z
    exact (tanStab_iff_coreStab M.sample M.D (fun _ => a.D_mem)
      (fun _ _ _ _ => a.D_eval ..) p e z).trans (phase_stab hp full mem e z)

variable [VisibilityAPI] [HaveTiltTrick] [TangentAPI]

theorem cover : CoverTheorem := by
  intro B _ _ L t G _ _ _ _ _ D l M cover full hp ext
  have k := phase full hp
  have h := hp.jetSetup
  obtain ⟨_,seed⟩ := VisibilityAPI.seed B D cover
  refine ⟨k, seed.recovered cover.continuous h.tape
    (RecoveryAPI.recovery h.tape h.label) (fun X x hx => ?_)⟩
  have eq : (fun z => D.eval z x) = fun z => M.sample.act (B.R.ofN X) z x :=
    funext fun _ => (ext.2 _ hx).trans (k.act ..)
  rw [eq]
  exact (MotionAPI.motion h full).tested _ _ ((k.core X x).mp (ext.1 hx))

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet

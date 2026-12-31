module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Hood
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Mane
public import OAI.NumberTheory.Langlands.LatticeModifications.Azimuth

/-! # Paired fee hood -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


open Probe

theorem hoodProof [Service] [Forge.DialLaw]
    [Bare.Hand] [Forge.BurstLaw] [OpenWater] [KeystoneLaw] [Upper.Theorem] :
    HoodAPI where
  hood { _ I K _ T x t U F a m b s } hb := by
    have age := hb.choose_spec.age
    refine ⟨?_,(azimuth age).grooved⟩
    have ray : (F.daylot s).Ok F s := Face.daylot_ok le_rfl
    obtain ⟨z,r,w⟩ := hb.fuse ray
    refine ⟨F,inferInstance,_, {
      ruler := z.ruler
      tag := (harness z).tag
      width := harness_width z
      zero := harness_zero z
      s := F.window F
      s' := costencil F (F.daylot s)
      route := mane (F.daylot s) F
      enters := window_enters F
      covers := F.window_covers
      cal := r.calibrated age
      cal' := w.calibrated hb
    },?_⟩
    change Function.Surjective (F.window F).label ∧ Tendsto (F.window F).label _ _
    rw [window_label]
    exact ⟨Function.surjective_id,tendsto_id⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel

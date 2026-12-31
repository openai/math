module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GlimmerAPI.Sunny
public import OAI.NumberTheory.Langlands.DG.Quot

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.SunArc
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Sunny
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SunPulse
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Basic.Bend

/-! Relief kit closure via pulse boot. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

public theorem GlimmerAPI.proved [DG.RoofLaw] : GlimmerAPI := by
  constructor
  intro I D ι _ M e d kill c b hd g h
  have k := Upper.sun_boot b h g (Batch.text_empty _) c.heq_shot
  let s : e.LitArc c d := ⟨b,hd,k.go⟩
  rw [b.bends.relief hd]
  refine ⟨s.ray, s.iso_ray _ (fun _ i j => k.whisk_iso i j), s.ray_comp, s.endo_go, ?_⟩
  intro z p
  exact (s.ray_comp p).trans (Edict.arrow_glimmer_zero b
    (.invited ⟨.extra (.shot (h.kill z)), Upper.sun_support c _ _, g⟩) p)

public theorem ReliefAPI.byGlimmer [GlimmerAPI] : ReliefAPI := by
  constructor
  · exact fun h => h.bends
  · intro I D ι _ M e d kill c b hd g h
    obtain ⟨η,i,-,-,k⟩ := GlimmerAPI.sunny c b hd g h
    exact ⟨η,i,k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

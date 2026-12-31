module

public import OAI.NumberTheory.Langlands.LatticeModifications.SunTurn

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Sunny
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SunPulse
import OAI.NumberTheory.Langlands.DG.DeepClose

/-! Closure: spoke law -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

public theorem spokeLaw : SpokeLaw := by
  -- As in the computation for Glimmer.
  let := DG.roofLaw
  constructor
  intro I D ι _ M c e d b hd g h
  have k := Upper.sun_boot b h g (Batch.text_empty _) c.heq_shot
  let s : e.LitArc c d := ⟨b,hd,k.go⟩
  exact ⟨s,s.iso_ray _ (fun _ i j => k.whisk_iso i j)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

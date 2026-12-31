module
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Spectrum.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Azimuth
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rim
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Continuous

/-! # The full packet spectrum -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


variable [Bare.Hand] [Forge.BurstLaw] [OpenWater] [KeystoneLaw] [Upper.Theorem]
variable [CastLaw] [Service] [MonocleAPI] [CanvasLaw] [HoodAPI] [IrisAPI] [PackLaw]

theorem fullSpectrum : Spectrum where
  sees hb c z w y B f hf Y r g S p := by
    have h := HoodAPI.hood hb
    obtain ⟨_,_,_,k,reach,-⟩ := h.wheel
    obtain ⟨v⟩ := MonocleAPI.get hb
    have many := azimuth hb.choose_spec.age
    apply Watches.records (v := v)
    exact many.all (fun q => Watches v S q f y)
      (watches_totals v S g hb hb.life.polished.toStocked)
      (fun d => (watches_track v S g hb d).mp)
      (fun _ one => watch_packet k reach v h.groove hb hf g S one) p

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel

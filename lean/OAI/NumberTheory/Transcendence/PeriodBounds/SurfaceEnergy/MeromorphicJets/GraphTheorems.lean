module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphData
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ThinDomains
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ShiftedProducts

/-!
# Collect scalar graph results
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

theorem Streams.of_prerequisites [ImmersionExistence] : Streams where
  exists_good hp := good_exists hp
  current hp _ hs := by
    have H : Sound _ _ := ⟨hp,hs⟩
    obtain ⟨b,hb,h⟩ := H.margin
    exact
      { decay := H.decay
        scale := H.scale
        margin := ⟨b,hb,h.good⟩
        exists_scope := scope_exists hp _
        hol_jets := fun ht _ _ _ hx _ _ => H.hol_jet ht hx _ _ _
        kits := H.jetKits }
  sluices hp _ hs _ hD := Sound.sluices ⟨hp,hs⟩ hD.1

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

module

public import OAI.NumberTheory.Transcendence.Deep.Et.Zar
public import OAI.NumberTheory.Transcendence.Geo.Scheme.ZarSites

/-! The map étale → Zariski, as a map of diagrams. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

abbrev etToZar : etSites.Map zarSites where
  app := EtSite.zar
  naturality f := (EtSite.zar_naturality f).symm

lemma etToZar_app (X) : etToZar.app X = EtSite.zar X := rfl

end OAI.NumberTheory.Transcendence

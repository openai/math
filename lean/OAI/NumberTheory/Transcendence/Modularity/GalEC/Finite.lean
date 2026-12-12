module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.GoodProof
public import OAI.NumberTheory.Transcendence.Modularity.EC.Hasse

/-!
# Wiring finite-field inputs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

theorem assemblyStepFinite [KernelTheory] [WeilTheory] : FiniteInput where
  card E _ h := card_torsion E h.ne_zero
  basis E _ h := tate_basis E h.ne_zero
  frob E i p q hc hn := trace_det_frob q E hc i p (fun h => hn (Subtype.ext h))
  hasse E q := hasse_bound q E

end OAI.NumberTheory.Transcendence.Modularity.EC

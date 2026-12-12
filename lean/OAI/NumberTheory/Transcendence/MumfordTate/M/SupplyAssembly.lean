module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Supply
public import OAI.NumberTheory.Transcendence.MumfordTate.M.SkeletonActual
public import OAI.NumberTheory.Transcendence.MumfordTate.M.SkeletonB
public import OAI.NumberTheory.Transcendence.MumfordTate.M.CrystalSkeletonF

/-! # Supplying measurements -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Deep.Rel

def FullVertical : Prop :=
  ∀ (pp : PP) [pp.Model], VerticalMatrix pp

end OAI.NumberTheory.Transcendence.Deep.Rel

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Deep Betti F

def FullFrobenius : Prop :=
  ∀ (pp : PP) [pp.Model], FrobeniusMatrix pp

theorem MeasuredB.assemblyStep [StiffGeometry] (hs : SkeletonActual)
    [MarkerDenom] (hv : Rel.FullVertical) : MeasuredB :=
  fun pp _ => (hs pp).measures_b (hv pp)

theorem MeasuredF.assemblyStep [StiffGeometry] (hs : SkeletonActual)
    (hk : KitClaim) (hf : FullFrobenius) : MeasuredF :=
  fun pp _ => (hs pp).measures_coverage hk (hf pp)

end OAI.NumberTheory.Transcendence.MumfordTate.M

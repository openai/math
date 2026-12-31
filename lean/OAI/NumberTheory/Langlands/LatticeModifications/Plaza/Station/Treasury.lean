module
public import OAI.NumberTheory.Langlands.LatticeModifications.ParTicket
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Premium

/-!
# Fare transfer

Under change of salon and aperture the fare credentials can be
reused; just check stock, festival, sparks, aperture bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall AG AG.Space Plaza

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {I : Type} {U : UFrame I}

open Moray

variable {D : Daylight S} {r : Reservoir} {C : Worth.Patch S}
variable {H : Station W U} {salon : Salon H.g} {a : ℚ}

lemma Site.alter (h : H.Site D r)
    (stock : salon.Stock r) (sp : salon.flare.Sparks)
    (ha : a ∈ Set.Ioo 0 (salon.pantry.rate D H.K)) : (H.alter salon a).Site D r := by
  have plan := h.fair.harmonious
  exact {
    fair := {
      sky := h.fair.sky
      harmonious := ⟨stock, plan.stamp, plan.belt, plan.colors, plan.j_pos, ha.1, ha.2⟩
      rainbow := h.fair.rainbow
      sparks := sp }
    viable := h.viable
    attained := h.attained
    apt := h.apt
    ci := h.ci }

lemma Serves.alter (h : H.Serves D r C)
    (stock : salon.Stock r) (sp : salon.flare.Sparks)
    (ha : a ∈ Set.Ioo 0 (salon.pantry.rate D H.K)) : (H.alter salon a).Serves D r C :=
  ⟨⟨h.toSite.alter stock sp ha, h.bond⟩, h.punch⟩

variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]

lemma Premium.alter (h : H.Premium D r C)
    (stock : salon.Stock r) (fest : salon.flare.Festival r) (sp : salon.flare.Sparks)
    (ha : a ∈ Set.Ioo 0 (salon.pantry.rate D H.K)) : (H.alter salon a).Premium D r C :=
  ⟨h.toServes.alter stock sp ha, fest, h.basisX⟩

lemma Fares.alter (h : H.Fares D r C)
    (stock : salon.Stock r) (fest : salon.flare.Festival r) (sp : salon.flare.Sparks)
    (ha : a ∈ Set.Ioo 0 (salon.pantry.rate D H.K)) : (H.alter salon a).Fares D r C :=
  ⟨h.toPremium.alter stock fest sp ha, h.basisY⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

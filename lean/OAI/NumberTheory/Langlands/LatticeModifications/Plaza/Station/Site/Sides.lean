module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune.Forecast

/-!
# Slotwise qualification at a site
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open Filter

open ArithmeticIntersections Arith Supply Solo Wall
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

namespace Site

variable {H} {D : Daylight S} {r : Reservoir} (h : H.Site D r)

include h

lemma range_a : H.a ∈ Set.Ioo 0 (H.salon.pantry.rate D H.K) :=
  ⟨h.fair.harmonious.pos, h.fair.harmonious.lt⟩

lemma plans_good : H.plans.P.Good :=
  h.fair.sky.siteGood

lemma gate_side (b : Bool) :
    H.salon.pantry.Gate r H.K H.t ((H.θ.site H.t).side b)
      (if b then H.θ.pair.y else H.θ.pair.x) := by
  have q := h.fair.harmonious.gate h.plans_good b
  cases b <;> exact q

lemma rank_side (b : Bool) :
    H.p.RankDeck ((H.θ.site H.t).side b) {H.i.card} H.recd where
  ne := (h.gate_side b).ne
  under := h.rank.under
  covers _ ha :=
    have sub : (H.θ.site H.t).side b ⊆ H.θ.pair.face := by
      cases b; exact Finset.subset_union_left; exact Finset.subset_union_right
    sub.trans (h.rank.covers _ ha)
  ok := h.rank.ok

end Site


end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

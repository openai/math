module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry.Bud
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune.Forecast

/-!
# Empty vacancy at either slot

With port law in force as on Day, there is always a paid vacancy.
Convenient when a customer needs to instantiate a mate in either slot
(e.g., when no readings to make in that slot). In particular, to
make a reading on X when no Y-pulse chosen yet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall Moray Plaza

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {D : Daylight S} {r : Reservoir} {c : Census}
  {I : Type} {U : UFrame I}

namespace Plaza.Station

variable {H : Station W U}

/-- The slot through which the X (true), Y (false) transaction takes place. -/
abbrev till (H : Station W U) (b : Bool) := (H.θ.site H.t).side b

abbrev tillNo (H : Station W U) (b : Bool) := if b then H.θ.pair.y else H.θ.pair.x

lemma Site.till_gate (h : H.Site D r) (b : Bool) :
    H.salon.pantry.Gate r H.K H.t (H.till b) (H.tillNo b) :=
  h.fair.harmonious.gate h.fair.sky.siteGood b

lemma Site.till_sub (h : H.Site D r) (b : Bool) :
    H.till b ⊆ H.P.face := by
  refine Finset.Subset.trans ?_ h.fair.sky.sub
  cases b
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

/-- If front is empty, cleared on request (at either slot). -/
theorem Site.clear_empty_front (h : H.Site D r)
    (port : Port W D r c) (b : Bool) {v : S.FanMap} (hv : v.front = ∅) :
    ∃ o, H.Clear D r b ⟨v, o⟩ := by
  have g := h.till_gate b
  have p := port H.P.toDonor
  exact (Pantry.draw_empty hv g.valid).serve g p.ignition.fuel p.lens

theorem Site.vacancy (h : H.Site D r) (port : Port W D r c) (b : Bool) :
    ∃ x, H.Clear D r b x := by
  let v : S.FanMap := ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun {i} => i.elim0⟩
  have hv : v.front = ∅ := by
    unfold FieldSetup.FanMap.front
    exact Set.iUnion_of_empty _
  obtain ⟨_, hx⟩ := h.clear_empty_front port b hv
  exact ⟨_, hx⟩

end Plaza.Station

end OAI.NumberTheory.Langlands.LatticeModifications

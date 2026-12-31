module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin
public import OAI.NumberTheory.Langlands.LatticeModifications.Entry
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Outer

/-!
# Use a smaller set of directions inside a larger palette of directions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] {W : Palace S}

/-- Thinning preserving the distinguished color.
`Thin` compares two sets of directions; its geometric hypothesis needs
a vector in the span of the smaller set having the same panel image as
some all-positive combination over the larger. Use the pitch property
for the slate's distinguished color. -/
theorem Slam.Polished.thin {s : Slam.Slate S} {a n} (h : Slam.Polished s a n)
    (P : Pulp W) (colors : P.t.colors = s.X)
    {j} {G : Face} (sub : G ⊆ s.G j) (pin : (s.hub j).val ∈ G) :
    P.Thin G (s.G j) := by
  refine ⟨sub, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le (Finset.image_subset_image sub) ?_
    rw [h.slots j, Finset.card_singleton]
    exact Finset.card_pos.mpr (Finset.Nonempty.image ⟨_, pin⟩ _)
  obtain ⟨w, pos, pol⟩ := h.pitch j
  let i : G := ⟨_, pin⟩
  refine ⟨Pi.single i 1, fun d => w d, fun d => Rat.cast_pos.mpr (pos d), ?_⟩
  rw [P.panels_polar, P.panels_polar, colors, pol]
  apply congrArg S.clock.span
  have col : s.X i = s.z := h.color j
  ext k
  rw [ClockData.polar_apply, Fintype.sum_eq_single i]
  · simp [col]
  intro d ne
  simp [Pi.single_eq_of_ne ne]

open Moray Plaza Wall

namespace Dais.Topic

variable [VelocityKit.{0}] {D : Daylight S} {q : Topic W}

theorem Licensed.thinX (h : q.Licensed D) : q.p.Thin q.ribbon.F (q.s.G 1) :=
  h.safe.slate.thin _ rfl q.ribbon.subF q.ribbon.pinF

theorem Licensed.thinY (h : q.Licensed D) : q.p.Thin q.ribbon.G (q.s.G 0) :=
  h.safe.slate.thin _ rfl q.ribbon.subG q.ribbon.pinG

variable [Reamp.{0}] [Serre.Available.{0}]
  {r : Reservoir} {s : Salon q.g} {a : ℚ}
  {I : Type} {U : UFrame I} {i : q.Pad U} {R : q.Recipe i}

theorem Licensed.outer (h : q.Licensed D)
    (w : q.Window D r s a) (sub : q.s.G 1 ⊆ q.P.face) :
    (q.station s a i R).Outer D (q.s.G 1) q.s.zone where
  sub := q.ribbon.subF
  broad := sub
  cove := h.safe.slate.cove h.safe.cusp 1
  lt := w.mem.2
  wide := h.safe.slate.basis q.g 1

theorem Licensed.inner (h : q.Licensed D)
    (w : q.Window D r s a) (sub : q.s.G 1 ⊆ i.card.shape) :
    (q.station s a i R).Inner D (q.s.G 1) q.s.zone where
  sub := q.ribbon.subF
  pad := sub
  cove := h.safe.slate.cove h.safe.cusp 1
  lt := w.mem.2
  wide := h.safe.slate.basis q.g 1

/-- To use these criteria across window choices,
it suffices to have service at one. -/
theorem ticketed_of_serves {C : Worth.Patch S} (safe : q.e.Safe D)
    (h : (q.station s a i R).Serves D r C) :
    q.Ticketed D r C i R :=
  have lic : q.Licensed D := ⟨safe, h.fair.sky.sub, h.viable, h.attained⟩
  lic.ticketed r h.bond h.punch

end Dais.Topic

end OAI.NumberTheory.Langlands.LatticeModifications

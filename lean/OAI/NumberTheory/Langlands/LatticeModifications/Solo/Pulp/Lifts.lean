module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Bias
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Prices for prescribed nominal lifts

Strengthening of the pricing credential on a palette enlargement:
can even ask for a **specific** tube price in the target chamber, if
station panels match for that price. Both real and imaginary parts.

For the nominal criterion and geometric interpretation of panels
see `Thin`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
  {P : Pulp W} {F G : Face}

/-- Lift existence over ℝ; nothing asserted about rationality. -/
lemma Thin.panel_lift (t : P.Thin F G) {z} (hz : z ∈ F.cone.tube) :
    ∃ w ∈ G.cone.tube, P.panels F (re z) = P.panels G (re w) ∧
      P.panels F (im z) = P.panels G (im w) := by
  obtain ⟨y, py, ey⟩ := t.hem (mem_tube.mp hz)
  refine ⟨rc (F.extendTo G (re z)) + ic y, ?_⟩
  rw [mem_tube, map_add, im_rc, im_ic, zero_add,
    map_add, re_rc, re_ic, add_zero, panels_extendTo P t.sub]
  exact ⟨py, rfl, ey⟩

lemma Oriented.shows_panels {x : F.cone.Venue} {y : G.cone.Venue}
    {g : x.C ⟶ y.C} (h : P.Oriented x y g) (s : F ⊆ G)
    {z w} (hz : z ∈ F.cone.tube) (hw : w ∈ G.cone.tube)
    (r : P.panels F (re z) = P.panels G (re w))
    (i : P.panels F (im z) = P.panels G (im w)) :
    g.Shows (x.P.price z) (y.P.price w) 1 := by
  apply h.passport.shows h.left.bench h.right.bench hz
  refine Chart.Quiet.redeems ?_ h.right.bench
    (h.admits.safe.maps_closed (F.cone.tube_subset_ctube hz)) hw
  rw [← rc_add_ic (w - F.route G z)]
  apply Chart.Quiet.add
  · apply h.nominal
    rw [map_sub, (F.route G).re_run, Face.route_zero, map_zero, zero_add,
      Face.route_vec, map_sub, panels_extendTo P s, r, sub_self]
  · apply Chart.Quiet.ic_of_silent
    apply h.nominal
    rw [map_sub, (F.route G).im_run, Face.route_zero, map_zero, zero_add,
      Face.route_vec, map_sub, panels_extendTo P s, i, sub_self]

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

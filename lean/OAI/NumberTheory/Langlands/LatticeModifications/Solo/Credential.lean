module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Bias
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Dart
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Palette entry credentials

For reading bias. Verify the price criterion for Show at matching panels.
Reduce to the admission case of palette entry.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S}
  {P : Pulp W} {G₀ G : Face}

lemma Pulp.Thin.peer (t : P.Thin G₀ G) {z} (hz : z ∈ G₀.cone.tube) :
    ∃ w ∈ G.cone.tube, P.panels G₀ (re z) = P.panels G (re w) ∧
      P.panels G₀ (im z) = P.panels G (im w) := by
  obtain ⟨y,hy,e⟩ := t.hem (mem_tube.mp hz)
  refine ⟨rc (G₀.extendTo G (re z)) + ic y, ?_⟩
  rw [mem_tube, map_add, map_add, re_rc, im_rc, re_ic, im_ic, zero_add, add_zero, panels_extendTo _ t.sub]
  exact ⟨hy,rfl,e⟩

lemma Pulp.Oriented.shows {x : Lab.Venue G₀.cone} {y : Lab.Venue G.cone} {f}
    (h : P.Oriented x y f) (sub : G₀ ⊆ G)
    {z w} (hz : z ∈ G₀.cone.tube) (hw : w ∈ G.cone.tube)
    (er : P.panels G₀ (re z) = P.panels G (re w))
    (ei : P.panels G₀ (im z) = P.panels G (im w)) :
    f.Shows (x.P.price z) (y.P.price w) 1 := by
  refine h.passport.shows h.left.bench h.right.bench hz
    (Chart.Quiet.redeems ?_ h.right.bench
      (h.admits.safe.maps_closed (G₀.cone.tube_subset_ctube hz)) hw)
  rw [← rc_add_ic (w - _), Face.route_apply, ← Face.route_lin, map_sub, map_sub (im),
    Route.re_lin, Route.im_lin, Face.route_vec]
  exact Chart.Quiet.add
    (h.nominal (by rw [map_sub, panels_extendTo _ sub, er, sub_self]))
    (Chart.Quiet.ic_of_silent (h.nominal (by rw [map_sub, panels_extendTo _ sub, ei, sub_self])))

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [W.Installed] [Desk W] [DayLaw]
  {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g} {k : Crown d} {j : ℕ} {c : Census}

lemma Bias.width_admission
    (h : Bias W c) (E : P.Brief z G j k c) (t : P.Thin G₀ G)
    (mode) {H} (u : 1 ≤ H) {e : Deck frame} {m} (act : P.ActDeck G e m (fun _ => H)) :
    (((P.film P.pol).years (fun _ => H)).stage frame).Admission mode G₀ m G m 1 := by
  have duty := E.viable.duty
  exact ⟨((t.act E act).age duty.toFits duty.warm).sale mode (act.age duty.toFits duty.warm)
    (.self _ t.sub t.slots), ((h.cut E t).width mode u act).admits⟩

lemma Bias.rank_admission
    (h : Bias W c) (E : P.Brief z G j k c) (t : P.Thin G₀ G)
    (mode) {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w}
    (far : b.Far w) {i : P.SeatPad U} (fit : (P.patch I).Fits ⊤ G P.face i) :
    ((P.seat.years I).stage U).Admission mode G₀ i.data G i.data 1 := by
  have duty := E.viable.duty
  have x := (Pulp.rankDeck (t.fits fit) (t.brief E).ne).age duty.toAwake
  have y := (Pulp.rankDeck fit E.ne).age duty.toAwake
  exact ⟨x.sale mode y (.self _ t.sub t.slots), ((h.cut E t).rank mode far fit).admits⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo

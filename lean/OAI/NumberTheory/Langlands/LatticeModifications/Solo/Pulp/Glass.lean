module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Literal
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Active

/-!
# Mirror an appointment's monetary units

The displacement calibration at ERA receipts at a
horizontal appointment vs its Realization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Filter PIT
open scoped _root_.Topology Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S} {P : Pulp W}
  {I : Type} {U : UFrame I} {m : (P.seat.script.theme I).Records}
  {f : Face}  {q : ℚ}


private lemma glass_aux (g : P.Fits) (b : Badge) (c : b.col ∈ P.face) :
    P.sched.ratio b = P.vol * P.t.sched.ratio b := by
  rw [← div_eq_iff (P.t.sched.ratio_pos b).ne', Schedule.ratio_compare,
    g.displacement _ c, S.clock.onsetProd_shift]
  simp [vol]

variable [VelocityKit.{0}]
    {d : Deck U} {x : Qty} {A : I → Tokens} {n : I → Marker}

/-- The test syntax doesn't see the unit displacement. -/
lemma ord_realize (a : OrdMark (m.station U f) x A n) :
    OrdMark ((P.realize m).station U f) x A n :=
  ⟨⟨a.white, ⟨a.width.supports, a.width.current, a.width.le, a.width.upper⟩,
    a.allowed, a.marked, a.gate, a.trim⟩, a.plain⟩

lemma RankDeck.unit_realize (h : P.RankDeck f d m) (g : P.Fits)
    {j} (s : f.slots = {j}) (a : OrdMark (m.station U f) x A n) :
    ∀ᶠ i in U.f, (m.station U f).unit n i =
      P.vol * ((P.realize m).station U f).unit n i := by
  filter_upwards [h.ok.scale, h.ok.tray, a.allowed.valid, a.allowed.fits, a.marked] with
    i scale tray valid fits mark
  let T := m.tray i
  let r := W.bg.fuel S
  have u : (m.scale i).unit (n i) = (r.regulator P.sched T).unit (n i) := by
    apply Finset.prod_congr rfl
    intro t ht
    rw [← tray] at scale
    change _ = ((W.bg.fuel S).regulator P.sched T).factor t
    rw [← g.price]
    exact scale _ (valid (mark.1.subset ht))
  change (m.scale i).unit (n i) = P.vol * (r.regulator P.t.sched T).unit (n i)
  rw [u, r.regulator_unit, r.regulator_unit, r.scale_unit, r.scale_unit]
  let b := ((n i).token j).markBadge
  have one : (n i).word = {(n i).token j} := by
    rw [Marker.word, mark.2.trans s, Finset.image_singleton]
  have c : b.col ∈ P.face :=
    h.sub (fits.2 _ (mark.1.subset (one ▸ Finset.mem_singleton_self _)) _ _ rfl)
  rw [one, Finset.prod_singleton, Finset.prod_singleton, glass_aux g _ c, mul_left_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

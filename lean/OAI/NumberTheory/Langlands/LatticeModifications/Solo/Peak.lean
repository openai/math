module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Piste
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Avalanche
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cloister
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lift
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.LoopEnter
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# On the appointment
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture DG Pair Illum _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Cryos
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] {W : Palace S}
  {P : Pulp W} {G₀ G : Face}

private lemma small (h : P.Thin G₀ G) (ne : G.Nonempty) : G₀.Nonempty := by
  have e : G₀.slots.Nonempty := h.slots.symm ▸ ne.image _
  simpa [Face.slots] using e

open _root_.Filter in
private lemma window {I} (U : UFrame I)
    {X : Lab.Venue G.cone} (nom : X.P.Nominal (P.panels G))
    (h : P.Thin G₀ G) :
    Lab.Window U (fun _ ↦ X) G₀.cone (G₀.route G) := by
  obtain ⟨y, hy, eq⟩ := h.hem G₀.cone.unit_pos
  refine ⟨_, ic (y - (G₀.route G).vec G₀.cone.unit), tendsto_const_nhds,
    .of_forall fun _ ↦ Chart.Quiet.ic_of_silent (nom ?_), ?_⟩
  · rw [map_sub, Face.route_vec, P.panels_extendTo h.sub, eq, sub_self]
  · rw [mem_tube, map_add, Route.im_run, Face.route_zero, map_zero, zero_add,
        Lab.base, im_ic, im_ic, add_sub_cancel]
    exact hy

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {i j : P.SeatPad U} {pol : P.act.Polished}

private lemma all_oriented (cut : P.Cutting pol G₀ G)
    (mode : Seal.Mode) (fit : (P.patch I).Fits ⊤ G P.face i) :
    P.Oriented (P.chapel G₀ i mode) (P.chapel G i mode) (P.rankEntry mode G₀ G i) := by
  -- Any Far itinerary (as in Exo Prize Maker).
  refine cut.rank mode (b := .left U (fun _ ↦ UFrame.omega)) (w := fun j ↦ j.2) ?_ fit
  exact .of_forall fun _ _ h =>
    (tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop) h

variable [Db.Law] [WinchLaw] [DayLaw] [Theme.GrowLaw] [BareLaw] [Price.InitialAPI]

private lemma enter (w : P.Awake) (ne : G.Nonempty)
    (cut : P.Cutting pol G₀ G) (mode)
    (h : P.Thin G₀ G) (ci : U.CI)
    (fit : (P.patch I).Fits ⊤ G P.face i) :
    Down P.snowLight mode P.ask P.face G₀ G i i (P.rankEntry mode G₀ G i) := by
  have sub := fit.pal.1.trans fit.pal.2
  have ne' := small h ne
  have ring := w.ringing ci ne sub
  have ring' := w.ringing ci ne' (h.sub.trans sub)
  have l := bareLaw W.bg.N.op mode
  have o := all_oriented cut mode fit

  have once := threshold_of_pads l.toBasicLaw ring.once h.sub h.slots ne'
    (fun _ g ↦ (all_oriented cut mode g).admits)
  have twice := threshold_of_pads l.toBasicLaw ring.twice h.sub h.slots ne'
    (fun _ g ↦ (all_oriented cut mode g).admits)
  exact ⟨⟨_, _, ring'⟩, fits_narrow h.sub fit, o.fall h,
    Slalom.gate (once.gate_fits fit),
    Loop.enter l ci once twice fit (window U o.nominal h)⟩

variable [CoreLaw] [BookLaw]

private lemma walk (mode : Seal.Mode) (w : P.Awake) (ne : G.Nonempty)
    (ci : U.CI) (fi : (P.patch I).Fits ⊤ G P.face i) (fj : (P.patch I).Fits ⊤ G P.face j)
    (le : i.tempo ≤ j.tempo) :
    Down P.snowLight mode P.ask P.face G G i j (P.snowWalk mode G i j) :=
  Down.walk (w.ringing ci ne (fi.pal.1.trans fi.pal.2)) fi fj le

variable (cur : ∀ {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [TensorMeasured N] [AllLengths N], Law.JoinPrinciple N → CurtainLaw N)
include cur

omit [VelocityKit] [WinchLaw] [Theme.GrowLaw] [BareLaw] in
private lemma descend {mode e} (d : Down P.snowLight mode P.ask P.face G₀ G i j e) :
    P.Descends mode G₀ G i j e :=
  ⟨d.fall.thrift, d.bora cur, d.squall cur, d.slab⟩

lemma avalanche_peak [TimeLaw] [Law.Calc]
    [W.Installed] [Solo.Desk W]
    {c} (b : Bias W c) : Avalanche W c where
  walk := by
    intro mode _ _ _ _ _ _ v ne ci _ fi fj le
    exact descend cur (walk mode v.duty.toAwake ne ci fi fj le)
  enter := by
    intro mode _ _ _ _ _ _ _ _ _ _ _ E h ci _ fj
    exact descend cur (enter E.viable.duty.toAwake E.ne (b.cut E h) mode h ci fj)
  proxy := by
    intro mode _ _ _ _ _ _ _ _ _ _ _ _ E h ci _ fi fj le
    have w := E.viable.duty.toAwake
    exact descend cur ((walk mode w (small h E.ne) ci fi (fits_narrow h.sub fj) le).comp
      (enter w E.ne (b.cut E h) mode h ci fj))
  counts h := h.counts

end OAI.NumberTheory.Langlands.LatticeModifications.Solo

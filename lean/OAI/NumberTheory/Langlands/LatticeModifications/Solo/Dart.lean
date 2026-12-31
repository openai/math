module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Lace
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Twine
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.SeamsPull

/-! # Bias from horizontal quiet -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S}

variable {c : Census} {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
  {k : Crown d} {G₀ G : Face} {j : ℕ} (E : P.Brief z G j k c)
  {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}

namespace Pulp.Thin

variable (t : P.Thin G₀ G)
include t

lemma brief (E : P.Brief z G j k c) : P.Brief z G₀ j k c :=
  { E with sub := t.sub.trans E.sub, slots := t.slots.trans E.slots }

lemma act (E : P.Brief z G j k c) {H : ℝ} {e : Deck frame} {m}
    (h : P.ActDeck G e m (fun _ => H)) :
    P.ActDeck G₀ e m (fun _ => H) :=
  ⟨⟨(t.brief E).ne,h.under,fun _ p => t.sub.trans (h.covers _ p)⟩,h.ok,h.wide⟩

omit [VelocityKit] in
lemma fits {i : P.SeatPad U} (h : (P.patch I).Fits ⊤ G P.face i) :
    (P.patch I).Fits ⊤ G₀ P.face i :=
  (sector_sub t.sub).apt h

omit [VelocityKit] in
lemma admits {x : Lab.Venue G.cone} (k : Crown d) (h : P.Subdued z G d x) :
    x.P.Admits G₀.cone (G₀.route G) := by
  obtain ⟨a,y,p,e⟩ := t.axes
  apply (h.nominal k).admits h.staffed.bench (G₀.safe_route G) (x := a) p
  rwa [Face.route_vec, panels_extendTo P t.sub]

omit [VelocityKit] in
lemma reaches {x : J → Lab.Venue G.cone}
    (n : ∀ᶠ j in V.f, (x j).P.Nominal (P.panels G)) :
    Window V x G₀.cone (G₀.route G) := by
  obtain ⟨y,p,e⟩ := t.hem G₀.cone.unit_pos
  let u := y - G₀.extendTo G G₀.cone.unit
  have z : P.panels G u = 0 := by
    rw [map_sub, panels_extendTo P t.sub, e, sub_self]
  refine ⟨_, ic u, tendsto_const_nhds,
    n.mono (fun _ h => Chart.Quiet.ic_of_silent (h z)), ?_⟩
  rw [mem_tube, map_add, Route.im_run, Lab.base, im_ic, im_ic, Face.route_vec,
    add_assoc, add_sub_cancel]
  exact (G₀.safe_route G).zero.add_pos p

end Pulp.Thin

variable [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Desk W] [BareLaw]

namespace Lace

variable (l : Lace W c)
  (t : P.Thin G₀ G)
include E l t

lemma orient (mode) {H : ℝ} (h : 1 ≤ H) {e : Deck frame} {m}
    (a : P.ActDeck G e m (fun _ => H)) :
    P.Oriented
      (((P.film P.pol).years (fun _ => H)).venue frame mode G₀ m)
      (((P.film P.pol).years (fun _ => H)).venue frame mode G m)
      (P.widthEntry P.pol mode G₀ G H m) := by
  have duty := E.viable.duty
  have a₀ := t.act E a
  have v := l.width E mode h a
  have v₀ := l.width (t.brief E) mode h a₀
  have r := t.admits k v
  exact ⟨v₀.staffed, v.staffed, (bareLaw _ mode).base.enter ⟨t.sub,t.slots,
    (a₀.age duty.toFits duty.warm).grown, (a.age duty.toFits duty.warm).grown,r⟩,r,v.nominal k⟩

lemma at_width (mode) (far : b.Far w) :
    ∀ᶠ j in V.f, P.Oriented (P.window P.pol G₀ mode (w j)) (P.window P.pol G mode (w j))
      (P.widthEntry P.pol mode G₀ G (w j) (P.terminal P.pol).data) :=
  (far.lim.eventually (eventually_ge_atTop 1)).mono fun _ h =>
    l.orient E t mode h (E.viable.duty.actDeck_terminal E.sub E.ne h)

lemma reaches (mode) (far : b.Far w) :
    Window V (fun j => P.window P.pol G mode (w j)) G₀.cone (G₀.route G) :=
  t.reaches ((l.at_width E t mode far).mono fun _ h => h.nominal)

variable [Theme.GrowLaw] [CableKit] [BookLaw] [Price.InitialAPI]

lemma cut : P.Cutting P.pol G₀ G where
  width mode _ h _ _ a := l.orient E t mode h a
  rank := by
    intro mode I J U V b w far i fit
    have f₀ := t.fits fit
    have v := l.rank E mode far fit
    have v₀ := l.rank (t.brief E) mode far f₀
    have finale := E.viable.duty.finale far
    have r := t.admits k v
    exact ⟨v₀.staffed, v.staffed, (bareLaw _ mode).base.enter ⟨t.sub,t.slots,
      (finale.shot (t.brief E).ne f₀).delivers.src, (finale.shot E.ne fit).delivers.src,r⟩,
      r,v.nominal k⟩
  credit := by
    intro I J U V b w far i fit mode μ χ ok
    have finale := E.viable.duty.finale far
    have r := finale.shot E.ne fit
    have r₀ := finale.shot (t.brief E).ne (t.fits fit)
    have law := bareLaw W.bg.N.op mode
    have a := l.at_width E t mode far
    have q := l.reaches E t mode far
    have stock := r.choir.stock law
    have stock₀ := r₀.choir.stock law
    have cheap := q.cheap stock₀ stock tendsto_const_nhds (a.mono fun _ h => h.passport)
    exact ok.pull_send stock₀.inPrint.valid stock.inPrint.valid cheap.canSend
      (Shift.Fires.entry_square law r₀ r t.sub t.slots q (a.mono fun _ h => h.admits))

omit E t

theorem bias : Bias W c := by
  refine ⟨fun E t => l.cut E t, ?_, ?_⟩
  · intro P _ _ _ _ _ _ E mode _ _ _ _ act
    have duty := E.viable.duty
    exact (bareLaw _ mode).base.enter_id (act.age duty.toFits duty.warm).grown
  · intro P _ _ _ _ _ _ E mode _ _ _ _ _ _ far _ fit
    exact (bareLaw _ mode).base.enter_id ((E.viable.duty.finale far).shot E.ne fit).delivers.src

end Lace
end OAI.NumberTheory.Langlands.LatticeModifications.Solo

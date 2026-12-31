module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Concourse
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Transit
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.ReturnFlight
import OAI.NumberTheory.Langlands.LatticeModifications.Rebook
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leg

/-! # Radio

Refinancing travel to any requested joint leg via maneuvers.
Combining a return flight (fixed airport pricing, both ways
between decks), ordinary flight and rebooking.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

open Lander Supply Snap _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall Teller
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

  {b : Album x U} {border : Legend.Patch l}
  {a a' : b.Snap} {y y' : ℕ → S.QuakeShape}
  {f g : Face} {j : ℕ} {J : S.Jog} {r : ℝ}
  {B B' : Forecourt l} {O : B.Stage f} {O' : B'.Stage f}
  [Serre.Available.{0}]

abbrev Snap.Hears (a a' : b.Snap) (j : ℕ) (O : B.Stage f) (X : B.A.Rig) :=
  ((a.angle j O).deposit X).Hear ((a'.angle j O).deposit X)
    b.run.buttons (fun _ => S.clock.totalDim) (.id _) 1

namespace Enlisted

open CategoryTheory.Langlands

variable [U.CI] [LocalCore C] [SemTensor C] [TailTensor C] [PrintLaw]
  [Deposit.TowerLaw] [Berth.HangarLaw] [BookLaw] [SealLaw] [Price.InitialAPI]
  [Deposit.RoundTrip]
  (h : b.Enlisted border)

include h

lemma track_hears (k : Track f a a')
    (ox : O.Active border a.t j) {X} (x : O.book.shelf.Active X) :
    a.Hears a' j O X ∧ a'.Hears a j O X := by
  have p := k.source.admitted ox
  have q := k.target.admitted ((active_congr k.same).mp ox)
  have jog : (FieldSetup.Jog.still (S := S)).Runs f a.t a'.t j := by
    change (FieldSetup.Jog.still (S := S)).Runs f a.t a'.sight.2 j
    rw [← k.same]
    exact ⟨rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩
  let i := Ordnance.Quote.Leg.refl (O.book.quote X x)
  have e : ((a.angle j O).deposit X).LiftOff ((a'.angle j O).deposit X) (.id _) 1 := by
    refine h.liftOff p q jog k.deck k.rate (hx := x) (hy := x)
      {i with base := (Face.extendTo_self _).symm, run := fun hc hd t => i.run hc hd ?_}
    obtain ⟨z,z',j,rfl,rfl⟩ := t
    exact congrArg _ (eq_of_heq j.2)
  have l := (h.linked p).at_gate x
  have t := (h.linked q).at_gate x
  obtain ⟨_,la,_⟩ := k.source.focus
  obtain ⟨_,ta,_⟩ := k.target.focus
  exact ⟨e.hear l t,Deposit.RoundTrip.back l t e
    (h.age la k.source.nonempty k.source.covers)
    (h.age ta k.target.nonempty k.target.covers)
    k.deck k.cofinal⟩

variable [MintLaw]

lemma sidestep_hears (k : Sidestep f a a')
    (ox : O.Active border a.t j) {X} (x : O.book.shelf.Active X) :
    a.Hears a' j O X ∧ a'.Hears a j O X := by
  have oy := (active_congr k.same).mp ox
  obtain ⟨v,w,u,d,t⟩ := k
  have ov := (active_congr u.same).mpr ox
  have u' := h.track_hears u ov x
  have d' := h.track_hears d ov x
  have t' := h.track_hears t oy x
  constructor
  · have p := (u'.2.next d'.1).next t'.2
    rw [mul_one,mul_one] at p
    exact p
  · have p := (t'.1.next d'.2).next u'.1
    rw [mul_one,mul_one] at p
    exact p

theorem radio (k : Maneuver f a a' r) (jog : J.Runs f a.t a'.t j)
    (ox : O.Active border a.t j) (oy : O'.Active border a'.t j)
    {X Y} {x : O.book.shelf.Active X} {y : O'.book.shelf.Active Y}
    (i : (O.book.quote X x).Leg (O'.book.quote Y y)
      ((a.angle j O).compare (a'.angle j O') J) LinearMap.id) :
    ((a.angle j O).deposit X).Hear ((a'.angle j O').deposit Y)
      b.run.buttons (fun _ => S.clock.totalDim) i.map r := by
  obtain ⟨v,w,u,d,k⟩ := k
  have jg : J.Runs f v.t w.t j := by
    change J.Runs f v.sight.2 w.sight.2 j
    rw [← u.same,← d.same]
    exact jog
  have p := k.source.admitted ((active_congr u.same).mp ox)
  have q := k.target.admitted ((active_congr d.same).mp oy)
  have e := h.liftOff p q jg k.deck k.rate (hx := x) (hy := y)
    {i with base := i.base.trans (Face.extendTo_self _).symm}
  have pass := e.hear ((h.linked p).at_gate x) ((h.linked q).at_gate y)
  have full := ((h.sidestep_hears u ox x).1.next pass).next (h.sidestep_hears d oy y).2
  rw [one_mul,mul_one] at full
  exact full

theorem radio_joint
    (la : a.Lane f) (la' : a'.Lane g)
    (tempo : a.lastTempo = a'.lastTempo)
    (sub : f ⊆ g) (slots : f.slots = {j}) (slots' : g.slots = {j})
    (cross : P.Crosses U f a.t a'.t r)
    (jog : J.Runs f a.t a'.t j)
    {q : l.Quake} {hs : q.SoundWave}
    {A : Ordnance (q.form hs)} {T : q.Table hs A}
    (ox : O.Active border a.t j)
    (wo : T.Worthy border) (eq : a'.t.venue.quake j = q)
    {X Y} {x : O.book.shelf.Active X} {y : (a'.joint j g T).stage.book.shelf.Active Y}
    (k : (O.book.quote X x).Leg ((a'.joint j g T).stage.book.quote Y y)
      ((a.angle j O).compare (a'.joint j g T) J) (f.extendTo g)) :
    ((a.angle j O).deposit X).Hear ((a'.joint j g T).deposit Y)
      b.run.buttons (fun _ => S.clock.totalDim) k.map r := by
  have lf := la'.mono sub la.nonempty
  have e := h.maneuver la lf tempo cross
  have aug : Theme.Records.Augment U f a'.m g a'.m 1 := .self _ sub (slots.trans slots'.symm)
  have y₀ := wo.active slots lf.fits.legal eq
  have y₁ := wo.active slots' la'.fits.legal eq
  have q₀ : (a'.joint j f T).Admitted border := lf.admitted y₀
  have q₁ : (a'.joint j g T).Admitted border := la'.admitted y₁
  have ok : (T.book f (a'.t.sched.paint f)).ok Y := by
    rw [wo.ok _ _ g (a'.t.sched.paint g)]
    exact y.ok
  have left : (T.book f (a'.t.sched.paint f)).shelf.Active Y := ⟨ok, y₀.healthy ok⟩
  obtain ⟨i,v,map⟩ := Ordnance.ChartBook.rebook sub (wo.matching _ sub Y) left y k
  have r₁ := h.radio e jog ox y₀ i
  have lift : ((a'.joint j f T).deposit Y).LiftOff ((a'.joint j g T).deposit Y) v.map 1 := by
    refine h.liftOff q₀ q₁ (J := .still) ⟨rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩ le_rfl aug
      (hx := left) (hy := y) {v with run := fun hc hd t => v.run hc hd ?_}
    obtain ⟨z,z',j,rfl,rfl⟩ := t
    exact congrArg _ (eq_of_heq j.2)
  have a := r₁.next (lift.hear ((h.linked q₀).at_gate left) ((h.linked q₁).at_gate y))
  rw [mul_one] at a
  exact a.congr ⟨k.good,sub,k.base⟩ (map.trans
    (v.good.deskHom_comp i.good left.healthy y.healthy).symm)

end Enlisted

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rink
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Fly
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.YearInk
import OAI.NumberTheory.Langlands.LatticeModifications.Rebook
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise

/-!
# Retention at the requested palette of the **target**, with earlier prices

Given a price leg at a joint reading, one can see it as the right leg
of an angle. Both sides of the angle pose at the **target** (snapshot,
rig). The earlier probes obtained via this angle are thus on the paid
price system at that target on the earlier palette.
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
  {D : Vox R p C} {x : Tape P D}


namespace Enlisted

open CategoryTheory.Langlands

variable [U.CI] [LocalCore C] [SemTensor C] [TailTensor C]
    {b : Album x U} {border : Legend.Patch l}
    {a : b.Snap} {f g : Face} {j : ℕ}
    {q : l.Quake} {hs : q.SoundWave}
    {A : Ordnance (q.form hs)} {T : q.Table hs A}

/-- Restriction of the pose to a smaller palette. -/
theorem at_subpalette
    (h : b.Enlisted border) (lg : a.Lane g)
    (sub : f ⊆ g) (ne : f.Nonempty) (slots : f.slots = {j}) (slots' : g.slots = {j})
    (wo : T.Worthy border) (eq : a.t.venue.quake j = q)
    {Y} (y : (a.joint j g T).stage.book.shelf.Active Y) :
    (a.joint j f T).Admitted border ∧ (a.joint j g T).Admitted border ∧
    ∃ u, ∃ v : ((a.joint j f T).stage.book.quote Y u).Leg
        ((a.joint j g T).stage.book.quote Y y) Eq (f.extendTo g),
      v.map.fee = LinearMap.id ∧
      Angle ((a.joint j f T).deposit Y) ((a.joint j g T).deposit Y) (.id _) v.map := by
  have lf := lg.mono sub ne
  have aug : Theme.Records.Augment U f a.m g a.m 1 := .self _ sub (slots.trans slots'.symm)
  have y₀ := wo.active slots lf.fits.legal eq
  have y₁ := wo.active slots' lg.fits.legal eq
  have q₀ : (a.joint j f T).Admitted border := lf.admitted y₀
  have q₁ : (a.joint j g T).Admitted border := lg.admitted y₁
  have ok : (T.book f (a.t.sched.paint f)).ok Y := by
    rw [wo.ok _ _ g (a.t.sched.paint g)]
    exact y.ok
  have left : (T.book f (a.t.sched.paint f)).shelf.Active Y := ⟨ok, y₀.healthy ok⟩
  obtain ⟨v,idfee⟩ := Ordnance.ChartBook.matches_widen sub (wo.matching _ sub Y) left y
  have z : Angle ((a.joint j f T).deposit Y) ((a.joint j g T).deposit Y) (.id _) v.map := by
    refine h.angle q₀ q₁ (J := .still) ⟨rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩ le_rfl aug
      (hx := left) (hy := y) (.refl _) {v with run := fun hc hd t => v.run hc hd ?_}
    obtain ⟨z,z',j,rfl,rfl⟩ := t
    exact congrArg _ (eq_of_heq j.2)
  exact ⟨q₀,q₁,left,v,idfee,z⟩

/-- Any incoming leg presents earlier prices. -/
theorem inlet
    {R₀ : Roster} {S₀ : Wall.Shape R₀} {B : Ordnance S₀} {d : B.Quote f}
    {m : B.Call → A.Call → Prop}
    (h : b.Enlisted border) (lg : a.Lane g)
    (sub : f ⊆ g) (ne : f.Nonempty) (slots : f.slots = {j}) (slots' : g.slots = {j})
    (wo : T.Worthy border) (eq : a.t.venue.quake j = q)
    {Y} {y : (a.joint j g T).stage.book.shelf.Active Y}
    (k : d.Leg ((a.joint j g T).stage.book.quote Y y) m (f.extendTo g)) :
    (a.joint j f T).Admitted border ∧ (a.joint j g T).Admitted border ∧
    ∃ u, ∃ (i : d.Leg ((a.joint j f T).stage.book.quote Y u) m LinearMap.id)
      (v : ((a.joint j f T).stage.book.quote Y u).Leg ((a.joint j g T).stage.book.quote Y y)
        Eq (f.extendTo g)),
      v.map.comp i.map = k.map ∧ v.map.fee = LinearMap.id ∧
      Angle ((a.joint j f T).deposit Y) ((a.joint j g T).deposit Y) (.id _) v.map ∧
      i.map.fee = k.map.fee ∧
      Angle ((a.joint j f T).deposit Y) ((a.joint j g T).deposit Y) i.map k.map := by
  obtain ⟨q₀,q₁,left,v',id',z⟩ := h.at_subpalette lg sub ne slots slots' wo eq y
  obtain ⟨i,v,map,fee,idfee⟩ := Ordnance.ChartBook.rebook_map sub (wo.matching _ sub Y) left y k
  have same : v'.map = v.map :=
    Counter.Map.ext (v'.base.trans v.base.symm) (id'.trans idfee.symm)
  rw [same] at z
  refine ⟨q₀,q₁,left,i,v,map,idfee,z,fee,?_⟩
  rw [← map]
  exact z.trim (e := i.map) ⟨i.good, le_rfl, i.base.trans (Face.extendTo_self _).symm⟩
    d.healthy left.healthy y.healthy

/-- Earlier rig prices on the same pose. -/
theorem local_angle
    (h : b.Enlisted border) {P : a.Photo} (admitted : P.Admitted border)
    {X Y} {x : P.stage.book.shelf.Active X} {y : P.stage.book.shelf.Active Y}
    (k : (P.stage.book.quote X x).Leg (P.stage.book.quote Y y) Eq LinearMap.id) :
    Angle (P.deposit X) (P.deposit Y) (.id _) k.map := by
  have aug : Theme.Records.Augment U P.g a.m P.g a.m 1 := .self _ le_rfl rfl
  refine h.angle admitted admitted (J := .still) ⟨rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩ le_rfl aug
    (hx := x) (hy := y) (.refl _) {k with
      base := k.base.trans (Face.extendTo_self _).symm
      run := fun hc hd t => k.run hc hd ?_}
  obtain ⟨_,_,j,rfl,rfl⟩ := t; exact congrArg _ (eq_of_heq j.2)

/-- Collect credentials for probe pricing at exactly the photo's movie
till. Use this on each side of a comparison and rewrite with the equality
before specializing to an object. -/
theorem purvey
    [Serre.Available.{0}] [MintLaw] [PrintLaw]
    (h : b.Enlisted border) {p₀ : a.Photo} (admitted : p₀.Admitted border)
    {X} (x : p₀.stage.book.shelf.Active X) :
    let d := p₀.deposit X
    d.Fits b.run.buttons (fun _ => S.clock.totalDim) ∧
    d.berth.mint.metal.Good ∧
    ∃ feasible, (p₀.stand.book X).till =
      Counter.Covenant.cash _ d.berth.B.test d.berth.relief d.berth.mint.metal.price feasible := by
  have page := h.page admitted
  have sends := page.sends X x.ok
  dsimp only
  exact ⟨page.fits X x.ok, (Heart.master _).metal, sends.feasible,
    congrArg Scene.Passbook.till sends.passbook⟩

end Enlisted
end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

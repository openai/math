module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Strings
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Comparison
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Hall
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Word
import OAI.NumberTheory.Langlands.DG.CpxMatrix
import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Season admission with wider packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Stock Supply DG Emission _root_.CategoryTheory Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T} {s : ℕ → ℕ}
variable {π : (I → Tokens) → Prop}

lemma Hall.lightTorch (k : Hall P s) (π) : (stock P π).Torch :=
  ⟨k.ready.dock,k.check π⟩

lemma Hall.lights (k : Hall P s) (a : (stock P π).Arsenal s) : (stock P π).Lights :=
  ⟨⟨k.ready,a.depot,a.toIdeal⟩,k.lightTorch π,(k.showAt a).det,k.high a⟩

structure Festival (P : Bonus.Port K T) (s : ℕ → ℕ) : Prop extends Hall P s where
  booth : Bandstand P

lemma Hall.festival (k : Hall P s) (b : P.bill.Setup)
    (seed : BankZone P.U P.H.region) (r : HasRole P.U P.H.roles) :
    Festival P s :=
  let a : P.H.Soil := .mk_stocked k.ready.key.basic.stock r
  let ⟨_,l⟩ := a.lane
  ⟨k,⟨b,k.lightTorch⟩,seed, fun i => (k.ready.key.aboard.furnished i).supply, a, ⟨_,l.1⟩⟩

structure Exhibit (P : Bonus.Port K T) (s : ℕ → ℕ) (π : (I → Tokens) → Prop) : Prop where
  booth : Bandstand P
  showAt : Show P s π
  surface : Surface P s π
  lights : (stock P π).Lights

lemma Festival.exhibit (k : Festival P s) (a : (stock P π).Arsenal s) : Exhibit P s π :=
  ⟨k.booth,k.showAt a,k.surf a,k.lights a⟩

omit [Serre.Available] in
private lemma update {T A : Type*} [Category* T] [Category* A] {G : Graph}
    (R : Roll G T A)
    (d : G.Obj → T → Prop)
    (m : ∀ i, ∀ {x y}, (x ⟶ y) → (R.obj i x ⟶ R.obj i y))
    (e : ∀ i x, d i x ↔ R.live i x)
    (h : ∀ i, ∀ {x y}, ∀ f : x ⟶ y, m i f = R.map i f) :
    {R with live := d, map := m} = R := by
  have t : d = R.live := by funext i x; exact propext (e i x)
  have u : @m = @R.map := by funext i x y f; exact h i f
  subst d; subst m; rfl

namespace Exhibit

variable (k : Exhibit P s π)
include k

theorem restrict :
    (rollL P π).via (stock P π).inclusion.f = roll P π :=
  update (roll P π) (fun a x => (rollL P π).live a (wider x))
    (fun a x y f => (rollL P π).map a (t := wider x) (u := wider y) ((stock P π).inclusion.f.map f))
    (fun a x => ⟨And.left,fun h => ⟨h,(k.surface.glint a x h).2.relax.nn⟩⟩)
    (fun a _ _ f => seeL_strict (Show.ctx a).sheet f)

lemma film (p : Axis P (studio P π) s) :
    (studioL P π).film (widerPencil p) = (studio P π).film p :=
  congrArg (Roll.via · p.f) k.restrict

lemma spot {a x} (h : (rollL P π).live a x) : (stock P π).SpotL (Show.ctx a) x :=
  ⟨⟨k.showAt.use a (holdsL x).used,h.1⟩,h.2⟩

lemma glint {a x} (h : (rollL P π).live a x) :
    GlintL (stock P π).s (Show.ctx a).stamp.mark (Show.plate a x.val) :=
  (k.spot h).glint (k.showAt.context a)

lemma realize {J : Type} [Finite J] (i : J → P.VL) (y) (supp : P.F.supports y)
    (w : ∀ j, P.F.White ((i j).val.width + y)) :
    ∃ x : (stock P π).Packet, x.val.tag.width = y ∧ (stock P π).test.rank x = 1 ∧
      ∀ j, (rollLL P π).live (i j) (wider x) := by
  have b := k.booth.stamp
  have pre j := Booth.broad (i j)
  have m j : WideL (stock P π).s (P.contextL (i j)).sheet :=
    ((pre j).meter_stamp b.1 (b.2 _ (pre j).allowed (pre j).usage.spare)).toWideL
  obtain ⟨t,a,p,_,r,g⟩ := k.lights.depot.jump Usage.empty supp (fun j => gap_fee (m j))
  let x : (stock P π).Packet := ⟨_,okTerm a p⟩
  refine ⟨x,r,(Upper.Word.rank_eq (e := P.bill.edict) ⟨t,a⟩),fun j => ?_⟩
  have h : Wide (stock P π).s (P.plateL (i j) x.val) :=
    (m j).straight a.packParcel.toClear
      ((pre j).stamped_fresh b.1 (k.booth.fresh _ (wider x))
        (b.2 _ x.ok.allowed x.ok.usage.spare)) (g j)
  have l : P.F.White (P.plateL (i j) x.val).tag.width := by
    rw [Booth.width, show x.val.tag.width = y from r]
    exact w j
  exact ⟨l, h.term.mono fun _ s j => l.nonneg.trans (s j).2.1⟩

variable [FoilLaw] [RoofLaw]

open cpx

lemma print (i) :
    (stock P π).testL.Print ((rollLL P π).live i)
      ((rollLL P π).obj i) ((rollLL P π).map i) := by
  refine ⟨k.booth.ink i,fun X n s => ?_⟩
  obtain ⟨j,f,g⟩ := k.booth.chords.solo i
  have h := k.showAt.context j
  obtain ⟨_,w,r⟩ := k.lights.reserve X n
  have v a := k.booth.forwards g (show (rollLL P π).live i _ from s a)
  let t : Cover X (k.lights.read h).dom := fun a => k.spot (a := j) (v a)
  have e : Acyclic ((k.lights.read h).apply X t) := by
    by_contra a
    exact r _ h (k.showAt.use j w.used) ⟨t,a⟩
  have a b := k.booth.acts g (show (rollLL P π).live i _ from s b)
  refine (Lights.acyclic_iso
    (permIso ((k.booth.ink (π := π) i).read.apply X s) ((k.lights.read h).apply X t)
      (Equiv.refl X.idx) (fun _ => rfl)
      (fun b => @asIso _ _ _ _ _ (a b)) ?_)).mpr e
  exact fun a b => (k.booth.natural f (X.d a b) (s a) (s b) (v a) (v b)).symm

lemma correct : (studioLL P π).Correct (P.F.light s) :=
  ⟨k.lights.rich k.surface.valid.rich,k.print,k.booth.tail,k.booth.natural⟩

lemma high (p : Axis P (studio P π) s) : (studioLL P π).High (widerPencil p) := by
  apply k.correct.high
  rw [Face.window_route,Face.route_self]
  exact Lab.Route.enters_id _

lemma valid : (studioLL P π).Valid P.F.cone (P.F.light s) :=
  let ⟨_,p,_⟩ := k.surface.shared
  ⟨k.correct,fun _ => id,⟨_,_,_,_,_,P.F.window_covers,k.high p⟩⟩

lemma pad (x : (stock P π).PacketL) :
    ∃ y, BeatenL P π x (wider y) := by
  obtain ⟨u,d⟩ := k.lights.toStageL.step x
  refine ⟨u.step d,(u.width d).symm,u.den d,u.unit k.lights.toStageL d,_,
    u.legal d,rfl,u.foil d,fun i h => ?_⟩
  have c := k.showAt.context i
  have l := k.spot h
  have t := k.lights.glyph (q := wider (u.step d)) (u.legal d) (u.foil d)
    (u.width d).symm c l ((spot_iff c (u.step d)).mpr
      ⟨k.showAt.use i (holds _).used, by
        change P.F.White (_ + (u.step d).val.tag.width)
        rw [u.width]
        exact l.white⟩)
  exact ⟨t.1, seeL_arrow (p := x) (q := wider (u.step d))
     (Show.ctx i).sheet (u.legal d), t.2⟩

theorem pairL : PairL P s π where
  valid := k.valid.pre P.inclL
  validSmall := k.surface.validSmall
  shared := by
    obtain ⟨l,r,a,_,h⟩ := k.surface.shared
    exact ⟨l,widerPencil r,a,fun i => k.high r (P.inclL.obj i),by rw [k.film]; exact h⟩
  glint _ _ := k.glint
  fit _ _ h := k.lights.torch.bright (k.glint h)
  restrict := k.restrict
  comparison := k.lights.comparison
  pad := k.pad

theorem pairLL : PairLL P s π where
  pair := k.pairL
  valid := k.valid
  glint _ _ := k.booth.glint
  fit _ _ := k.booth.fit
  forwards _ g _ := k.booth.forwards g
  acts _ g x h _ := ⟨k.booth.foil g x,k.booth.acts g h⟩
  inside _ _ := k.booth.inside
  realize _ _ := k.realize

end Exhibit

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

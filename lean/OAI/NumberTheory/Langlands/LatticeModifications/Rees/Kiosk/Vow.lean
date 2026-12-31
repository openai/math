module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Garnish
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Concourse

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk
open _root_.CategoryTheory DG
open Peak PIT Supply Lab Wall

def peer {C : Ac.{0}} {x y : C} (e : IsoA x y) : x ≅ y :=
  ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩

private theorem glue {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) {a b c a' c' : C} (m : a' ⟶ c') (x : a ⟶ b) (y : b ⟶ c)
    (α : a' ≅ a) (γ : c' ≅ c)
    (e : m ≫ γ.hom = α.hom ≫ x ≫ y)
    {u v w : D} (f : u ⟶ v) (g : v ⟶ w)
    (i : u ≅ F.obj a) (j : v ≅ F.obj b) (k : w ≅ F.obj c)
    (p : f ≫ j.hom = i.hom ≫ F.map x)
    (q : g ≫ k.hom = j.hom ≫ F.map y) :
    (f ≫ g) ≫ (k ≪≫ F.mapIso γ.symm).hom =
      (i ≪≫ F.mapIso α.symm).hom ≫ F.map m := by
  have h : (x ≫ y) ≫ γ.inv = α.inv ≫ m := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← e]
    simp
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
  rw [← Category.assoc g,q,Category.assoc,← Category.assoc f,p,Category.assoc,
    ← F.map_comp, ← F.map_comp, ← Category.assoc x, h, F.map_comp]


variable {r : Roster} {S : Wall.Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {w : Kiosk B}
  {z : Stamp B} {bid : v.Bids} {P : High v} {R : Crown v}
  {N : Mint R.heart}
  {G : Enh (cpx w.Seed) ((v.test bid).Rep N.metal.C)}


abbrev EndIso (N : Mint R.heart)
    (G : Enh (cpx w.Seed) ((v.test bid).Rep N.metal.C))
    (p : Duo x y v) (j : ℚ) (a : w.Seed) (q : (v.edict bid).Packet) (l : Bracket x y) :=
  (G.ob ((cpx.ι _).obj a)).h.obj ((v.test bid).gen.obj q) ≅
    N.up.obj (R.obj (Bracket.upper p l j))

structure TurnSquare (p : Duo x y v) (j : ℚ) {a b : w.Seed} {q r : (v.edict bid).Packet}
    {l h : Bracket x y}
    (i : EndIso N G p j a q l)
    (k : EndIso N G p j b r h)
    (f : a ⟶ b) (g : q ⟶ r) (m : Lots l h) : Prop where
  comm : (atV (G.h.map ((cpx.ι _).map f)) ((v.test bid).gen.obj q) ≫
      (G.ob ((cpx.ι _).obj b)).h.map ((v.test bid).gen.map g)) ≫
      k.hom =
    i.hom ≫ N.up.map (R.map _ (Bracket.upper p h j) (Bracket.amplify v m))

namespace Origin
open Garnish

variable (o : w.Origin p bid R z N G) (c : w.Facade p z bid P R)
  {j : ℚ} {a b : Garnish w x y}

def endpoint (u : Up p j a) : EndIso N G p j a.s (c.q j a) a.lot :=
  o.iso a.s _ (c.pair u) ≪≫ N.up.mapIso (peer (c.flip u)).symm

variable (j) in
def turn (φ : a.X ⟶ b.X) (ψ : a.Y ⟶ b.Y) : c.q j a ⟶ c.q j b :=
  ((c.atoll j).col a.Y).map φ ≫ ((c.atoll j).row b.X).map ψ

lemma endpoint_comm (u : Up p j a) (d : Up p j b)
    {s : a.s ⟶ b.s} {φ : a.X ⟶ b.X} {ψ : a.Y ⟶ b.Y} {m}
    (k : Presents x y s φ ψ m) :
    TurnSquare p j (o.endpoint c u) (o.endpoint c d) s (turn c j (a := a) (b := b) φ ψ) m := by
  constructor
  rcases k with ⟨rfl,h⟩ | ⟨σ,f,g,hs,l,rfl,r,rfl,rfl⟩
  · have h0 : Bracket.amplify v m = 0 := MX.ext fun _ _ => h _
    erw [h0, (c.credit.reads.zero _ _ (c.face u).source (c.face d).source).2]
    simp
  unfold turn
  erw [(c.atoll j).arrow l r]
  have i := c.ready.lit_forward (forward_of_arrow σ) (c.pair u)
  exact glue N.up _ _ _ (peer (c.flip u)) (peer (c.flip d))
    (c.license u d ⟨σ,f,g⟩ l r).2 _ _ _ _ _
    (o.seed _ (c.pair u) i σ s hs)
    (o.packet _ _ _ i (c.pair d) _ ((c.atoll j).go l r))


end Origin

@[instance_reducible]
def crest (p : Duo x y v) (R : Crown v) (j : ℚ) :
    Track (Lots (x := x) (y := y)) R.heart.C where
  obj a := R.obj (Bracket.upper p a j)
  map m := R.map _ _ (Bracket.amplify v m)

variable {h : ℚ} {i : Peak.Side} {l : Deck (passive x y i)}
  (o : w.Origin p bid R z N G) (c : w.Facade p z bid P R) (j : Window h)

open Garnish

private theorem board_vow {j : ℚ}
    (is : ∀ t : (w.rack x y h i l).trip,
      EndIso N G p j t.s.s (((c.atoll j).piste l).obj ⟨t.s.x,t.x,trivial⟩) (packet t))
    (step : ∀ (t u : (w.rack x y h i l).trip) f m, Witness t u f m →
      TurnSquare p j (is t) (is u) f.s.s (((c.atoll j).piste l).map
        (X := ⟨t.s.x,t.x,trivial⟩) (Y := ⟨u.s.x,u.x,trivial⟩) ⟨f.s.x,f.x⟩) m) :
    Nonempty (w.Receipt N (crest p R j) Witness
      ((w.rack x y h i l).board G ((c.atoll j).trail l))) := by
  refine ⟨⟨is, ?_⟩⟩
  intro t u f m e
  rw [Rack.board_step]
  exact (step t u f m e).comm

include o in
lemma vow (k : l.Good) :
    Nonempty (w.Receipt N (crest p R j) Witness
      ((w.rack x y ((p.C+1)*h) i l).board G ((c.atoll j).trail l))) := by
  have ht := fun t => (c.open_packet (j.prop.1.trans_le j.prop.2) k t).live c.ready.fits j
  cases i
  · have v : ∀ t : (w.rack x y ((p.C+1)*h) .X l).trip,
        Up p j (w := w) ⟨t.s.s, t.x, l.f.obj t.s.x⟩ := ht
    refine board_vow c (G := G) (j := j) (fun t => o.endpoint c (v t)) ?_
    intro t u f m e
    erw [Stand.piste_x]
    exact o.endpoint_comm c (v t) (v u) (s := f.s.s) (φ := f.x) (ψ := l.f.map f.s.x) (m := m) e
  · have v : ∀ t : (w.rack x y ((p.C+1)*h) .Y l).trip,
        Up p j (w := w) ⟨t.s.s, l.f.obj t.s.x, t.x⟩ := ht
    refine board_vow c (G := G) (j := j) (fun t => o.endpoint c (v t)) ?_
    intro t u f m e
    exact o.endpoint_comm c (v t) (v u) (s := f.s.s) (ψ := f.x) (φ := l.f.map f.s.x) (m := m) e

variable {H : Heart} {A : Mint H} {V : Track (Lots (x := x) (y := y)) H.C}
    {chosen : (a b : (w.rack x y h i l).trip) →
      (a ⟶ b) → Lots (packet a) (packet b) → Prop}
    {f g : (w.rack x y h i l).trip ⥤ A.metal.C.Obj}

def Receipt.pull (e : f ≅ g) (t : w.Receipt A V chosen g) :
    w.Receipt A V chosen f where
  iso a := e.app a ≪≫ t.iso a
  square a b u m p := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [← Category.assoc, e.hom.naturality, Category.assoc, t.square a b u m p]

include o in
theorem backed [Test.PushLaw] [RoofLaw] (k : l.Good)
    (valid : (w.rack x y ((p.C+1)*h) i l).Valid) :
    let r := w.rack x y ((p.C+1)*h) i l
    ∃ D : r.Pack N.metal.C,
      Nonempty (w.Receipt N (crest p R j) Witness ((r.glance _).obj D)) ∧
        (c.atoll j).Run l w _ G D := by
  obtain ⟨D,⟨e⟩,m⟩ := (c.atoll j).run l w _ G k valid c.credit.rich
  exact ⟨D, (vow o c j k).map (Receipt.pull e), m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk

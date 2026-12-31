module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Roll

/-! # Rolling coaching -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord.Tilt

open _root_.CategoryTheory DG PIT Filter

variable {T C A : Type*} [Category* T] [Category* C] [Category* A]
  {Q : Graph} {D : Type} [AddCommGroup D] {eff : D → Prop}

structure Steer (u : Tilt eff) (R : Roll (Q.box (relief eff)) T A)
    (y : Ray ((Q.box (relief eff)).Rep (T ⥤ A))) where
  frame (t : I) : (R.pre (u.turn Q t)).Frame (y.obj t)
  stroke (s : Seg) (v) (i) (l r) :
    ((y.seg s).app v).app i ≫ (((frame s.r).vertex v).iso i r).hom =
      (((frame s.l).vertex v).iso i l).hom ≫ R.stroke (u.edge Q s v) i

variable {P : Portrait T C A} {u : Tilt eff} {R : Roll (Q.box (relief eff)) T A}

theorem Steer.coaches
    (h : P.Clean) (r : P.Positive R)
    {x : (Q.box (relief eff)).Rep C} (d : P.Draws R x)
    {y : Ray ((Q.box (relief eff)).Rep C)} (n : u.Steer R (y.post P.view)) :
    u.Coaches x y := by
  obtain ⟨a⟩ := d
  have pos (t) : P.Positive (R.pre (u.turn Q t)) :=
    ⟨fun _ => r.live _,fun hi => r.ok hi⟩
  choose e w using fun t =>
    h.agree (x := y.obj t) (y := x.pre _) (pos t) (n.frame t) (a.pre _)
  refine ⟨⟨e,?_⟩⟩
  intro s v
  refine h.faithful (h.lit (pos s.l) ((n.frame s.l).vertex v)) (h.lit r (a.vertex _)) _ _ ?_
  filter_upwards [(pos s.l).live v,(pos s.r).live v] with i li ri
  apply (cancel_mono ((a.vertex _).iso i ri).hom).mp
  rw [P.view.map_comp,P.view.map_comp,NatTrans.comp_app,NatTrans.comp_app,
    Category.assoc, Category.assoc]
  have dl := w s.l v i li
  have dr := w s.r v i ri
  have b := a.naturality (u.edge Q s v) i li ri
  erw [dr,b, ← Category.assoc,dl]
  exact n.stroke s v i li ri

structure Wheel (T : Type*) [Category* T] where
  wind (t : I) : T ⥤ T
  veer (s : Seg) : wind s.l ⟶ wind s.r

structure Revolves (u : Tilt eff) (w : Wheel T) (R : Roll (Q.box (relief eff)) T A) where
  live {t v i} : R.live ((u.turn Q t).obj v) i → R.live v ((w.wind t).obj i)
  iso (t v i) : R.live ((u.turn Q t).obj v) i →
    (R.obj v ((w.wind t).obj i) ≅ R.obj ((u.turn Q t).obj v) i)
  map (t v) {i j} (f : i ⟶ j) (a b) :
    R.map v ((w.wind t).map f) ≫ (iso t v j b).hom =
      (iso t v i a).hom ≫ R.map _ f
  stroke (t) {v z} (e : (Q.box (relief eff)).edge v z) (i a b) :
    R.stroke e ((w.wind t).obj i) ≫ (iso t z i b).hom =
      (iso t v i a).hom ≫ R.stroke ((u.turn Q t).map e) i
  seg (s : Seg) (v i a b) :
    R.map v ((w.veer s).app i) ≫ (iso s.r v i b).hom =
      (iso s.l v i a).hom ≫ R.stroke (u.edge Q s v) i

structure Wheel.Winds {G : Graph} (w : Wheel T)
    (x : G.Rep (T ⥤ A)) (y : Ray (G.Rep (T ⥤ A))) where
  iso (t v) : (y.obj t).obj v ≅ w.wind t ⋙ x.obj v
  nat (t) {v z} (e : G.edge v z) (i) :
    ((y.obj t).map e).app i ≫ (iso t z).hom.app i =
      (iso t v).hom.app i ≫ (x.map e).app ((w.wind t).obj i)
  seg (s : Seg) (v i) :
    ((y.seg s).app v).app i ≫ (iso s.r v).hom.app i =
      (iso s.l v).hom.app i ≫ (x.obj v).map ((w.veer s).app i)

theorem triple {a b c d a' b' c' d' : A} {f : a ⟶ a'} {g : b ⟶ b'}
    {h : c ⟶ c'} {k : d ⟶ d'} {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ d}
    {x' : a' ⟶ b'} {y' : b' ⟶ c'} {z' : c' ⟶ d'}
    (p : f ≫ x' = x ≫ g) (q : g ≫ y' = y ≫ h) (r : h ≫ z' = z ≫ k) :
    f ≫ x' ≫ y' ≫ z' = (x ≫ y ≫ z) ≫ k := by
  rw [← Category.assoc, p,Category.assoc, ← Category.assoc g,q,Category.assoc,r]
  simp

variable {w : Wheel T}

def Revolves.steer (h : u.Revolves w R)
    {x y} (a : R.Frame x) (z : w.Winds x y) : u.Steer R y where
  frame t := {
    vertex v := {
      iso i l := (z.iso t v).app i ≪≫ (a.vertex v).iso _ (h.live l) ≪≫ h.iso t v i l
      naturality f l r := triple ((z.iso t v).hom.naturality f)
        ((a.vertex v).naturality _ (h.live l) (h.live r)) (h.map t v f l r) }
    naturality e i l r := triple (z.nat t e i)
      (a.naturality e _ (h.live l) (h.live r)) (h.stroke t e i l r) }
  stroke s v i l r := triple (z.seg s v i)
    ((a.vertex v).naturality _ (h.live l) (h.live r)) (h.seg s v i l r)

def Revolves.post (h : u.Revolves w R) (F : A ⥤ C) :
    u.Revolves w (R.post F) where
  live := h.live
  iso t v i l := F.mapIso (h.iso t v i l)
  map t v {_ _} f a b := (F.map_comp _ _).symm.trans
    ((congrArg F.map (h.map t v f a b)).trans (F.map_comp _ _))
  stroke t {_ _} e i a b := (F.map_comp _ _).symm.trans
    ((congrArg F.map (h.stroke t e i a b)).trans (F.map_comp _ _))
  seg s v i a b := (F.map_comp _ _).symm.trans
    ((congrArg F.map (h.seg s v i a b)).trans (F.map_comp _ _))

end OAI.NumberTheory.Langlands.LatticeModifications.Chord.Tilt

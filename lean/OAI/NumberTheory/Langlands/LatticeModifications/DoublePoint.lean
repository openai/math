module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

/-!
# Carrying a graph augmented by a single arrow

Bookkeeping for comparing readings of a lens plus an extra pair of arrows.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

open CategoryTheory Filter DG

variable {G H : Graph} {C T : Type*} [Category* C] [Category* T]

inductive Notch (a b : G.Obj) : G.Obj → G.Obj → Type
 | old {i j} : G.edge i j → Notch a b i j
 | cut : Notch a b a b

/-- Add one edge. -/
@[instance_reducible] def Plus (a b : G.Obj) : Graph where
  Obj := G.Obj
  edge := Notch a b

def core (a b : G.Obj) : Graph.Map G (Plus a b) where
  obj i := i
  map := Notch.old

def plusRoll (X : Roll G T C) (a b)
    (u : ∀ t, X.obj a t ⟶ X.obj b t) : Roll (Plus a b) T C where
  live := X.live
  obj := X.obj
  map := X.map
  stroke
  | .old e => X.stroke e
  | .cut => u

variable (S : Signal G H)

/-- Extend a signal by a specified image (no denominator needed on this edge). -/
def plus (a b) (e : H.edge (S.v a) (S.v b)) : Signal (Plus a b) H where
  v := S.v
  paths
  | .old f => S.paths f
  | .cut => Unit
  den
  | .old f => S.den f
  | .cut => fun _ => none
  num
  | .old f => S.num f
  | .cut => fun _ => e

variable {S} {a b : G.Obj} {e : H.edge (S.v a) (S.v b)}

theorem Full.plus (h : S.Full) : (S.plus a b e).Full
 | _, _, .old f => h f
 | _, _, .cut => ⟨()⟩

variable {x : (Plus a b).Rep C} {y : H.Rep C}

def Carry.core (c : (S.plus a b e).Carry x y) :
    S.Carry (x.pre (core a b)) y where
  iso := c.iso
  commute f := c.commute (.old f)
  isIso f := c.isIso (.old f)

theorem Carry.cut (c : (S.plus a b e).Carry x y) :
    (c.iso a).inv ≫ x.map .cut ≫ (c.iso b).hom = y.map e :=
  (Category.id_comp _).symm.trans (c.commute .cut ())

variable {Z : Roll (Plus a b) T C} {Y : Roll H T C}

/-- To extend a yoke to the new edge we just need the edge square. -/
def Yoke.plus (y : S.Yoke (Z.pre (core a b)) Y)
    (square : ∀ t p q r s, Z.stroke .cut t ≫ (y.iso b t r s).hom =
      (y.iso a t p q).hom ≫ Y.stroke e t) :
    (S.plus a b e).Yoke Z Y where
  iso := y.iso
  natural := y.natural
  isIso
  | .old f => y.isIso f
  | .cut => fun _ _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 _))
  commute
  | .old f => y.commute f
  | .cut => fun _ t p q _ _ =>
    (Category.id_comp _).trans ((congrArg _ (square t p q _ _)).trans (Iso.inv_hom_id_assoc ..))

variable {X : Roll G T C}

def Yoke.restrictLeft {W : Roll G T C} (y : S.Yoke X Y) (m : X.Match W) :
    S.Yoke W Y where
  iso i t p q := (m.iso i t p).symm ≪≫ y.iso i t (m.live p) q
  natural i _ _ f p q r s := by
    rw [← cancel_epi (m.iso i _ p).hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← m.test_assoc _ _ p r,
      Iso.hom_inv_id_assoc]
    exact y.natural _ _ _ _ _ _
  isIso d P t p q r s := y.isIso d P t (m.live p) q (m.live r) s
  commute d P t p q r s := by
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
      ← m.edge_assoc d t p r, Iso.hom_inv_id_assoc]
    exact y.commute _ _ _ _ _ _ _

@[reassoc]
private theorem slide (y : S.Yoke X Y) {i} {t u : T} (f : t ⟶ u) (p q r s) :
    (y.iso i t p q).inv ≫ X.map i f =
      Y.map (S.v i) f ≫ (y.iso i u r s).inv := by
  rw [← cancel_epi (y.iso i t p q).hom, Iso.hom_inv_id_assoc, ← Category.assoc,
    ← y.natural _ _ p q r s, Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc]
private theorem pin_nat (hY : Y.Natural) {i j} (d : G.edge i j) (P : S.paths d)
    {t u} (f : t ⟶ u) (pt : Y.live (S.v i) t) (pu : Y.live (S.v i) u) :
    S.pin Y d P t ≫ Y.map (S.v i) f =
      Y.map (S.v i) f ≫ S.pin Y d P u := by
  unfold pin
  cases S.den d P
  · simp
  · exact (hY _ f pt pu pt pu).symm

theorem Yoke.isNatural (y : S.Yoke X Y) (hs : S.Full) (hY : Y.Natural)
    (h : ∀ i t, X.live i t → Y.live (S.v i) t) : X.Natural := by
  intro i j d t u f a b c d'
  let P := (hs d).some
  have := y.isIso d P t a (h i t a) c (h j t c)
  rw [← cancel_mono (y.iso j _ d' (h j _ d')).hom,
      ← cancel_epi (y.iso i _ a (h i _ a)).inv,
      ← cancel_epi (S.pin Y d P t),
      Category.assoc (X.map i f), slide_assoc y f a _ b (h i _ b),
      pin_nat_assoc hY d P f (h i _ a) (h i _ b), y.commute,
      hY _ _ (h i _ a) (h i _ b) (h j _ c) (h j _ d'),
      Category.assoc (X.stroke d t), y.natural j f c (h j _ c),
      ← y.commute d P t a (h i _ a) c (h j _ c)]
  simp only [Category.assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

namespace OAI.NumberTheory.Langlands.LatticeModifications.Roll
open CategoryTheory DG

variable {G : Graph} {A B T : Type*} [Category* A] [Category* B] [Category* T]
    {X : Roll G T A}

theorem Natural.map (h : X.Natural) (F : A ⥤ B) : (X.post F).Natural := by
  intro i j e t u f a b c d
  simpa only [Functor.map_comp] using! congrArg F.map (h e f a b c d)

theorem Natural.of_map {F : A ⥤ B} [F.Faithful] (h : (X.post F).Natural) : X.Natural := by
  intro i j e t u f a b c d
  apply F.map_injective
  rw [F.map_comp, F.map_comp]
  exact h e f a b c d

theorem Frame.isNatural {x : G.Rep (T ⥤ A)} (h : X.Frame x) : X.Natural := by
  intro i j e t u f a b c d
  rw [← cancel_epi ((h.vertex i).iso t a).hom,
      ← (h.vertex i).naturality_assoc f a b,
      ← h.naturality e u b d, ← Category.assoc, (x.map e).naturality,
      Category.assoc, (h.vertex j).naturality f c d, h.naturality_assoc e t a c]

end OAI.NumberTheory.Langlands.LatticeModifications.Roll

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal
open CategoryTheory DG

variable {G H : Graph} {a b : G.Obj}
  {A B M N : Type*} [Category* A] [Category* B] [Category* M] [Category* N]
  {S : Signal G H} {e : H.edge (S.v a) (S.v b)}

set_option backward.isDefEq.respectTransparency false in
/-- Extra edge square extends after composing with an arbitrary map on old,
if the key generators determine transformations. -/
theorem spliceCut (hs : S.Full)
    (x : G.Rep A) (y : H.Rep B) (z : (Plus a b).Rep M)
    (F : A ⥤ B) (j : A ⥤ M) (p : M ⥤ N) (q : B ⥤ N)
    (dense : ∀ k : x.post (j ⋙ p) ≅ x.post (F ⋙ q),
      ∃ t : j ⋙ p ≅ F ⋙ q, ∀ i, t.hom.app (x.obj i) = k.hom.app i)
    (c : S.Carry (x.post F) y)
    (u : z.pre (core a b) ≅ x.post j)
    (v : (S.plus a b e).Carry (z.post p) (y.post q))
    {W} (t : x.obj b ⟶ W) :
    ∃ (l : p.obj (z.obj a) ≅ q.obj (y.obj (S.v a)))
      (r : p.obj (j.obj W) ≅ q.obj (F.obj W)),
      p.map (z.map .cut ≫ u.hom.app b ≫ j.map t) ≫ r.hom =
       l.hom ≫ q.map (y.map e ≫ (c.iso b).inv ≫ F.map t) := by
  let k := (Graph.Rep.isoPost u p).symm ≪≫ Carry.compare hs v.core (c.post q)
  obtain ⟨w,h⟩ := dense k
  refine ⟨v.iso a, w.app W, ?_⟩
  have sq : p.map (j.map t) ≫ (w.app W).hom =
      (Graph.Rep.isoPost u p).inv.app b ≫
        ((v.iso b).hom ≫ q.map (c.iso b).inv) ≫ q.map (F.map t) := by
    rw [← Category.assoc]
    exact (w.hom.naturality t).trans (congrArg (· ≫ _) (h b))
  have cancel : p.map (u.hom.app b) ≫ (Graph.Rep.isoPost u p).inv.app b = 𝟙 _ :=
    (Graph.Rep.isoAt (Graph.Rep.isoPost u p) b).hom_inv_id
  have edge : (v.iso a).inv ≫ p.map (z.map .cut) ≫ (v.iso b).hom = q.map (y.map e) :=
    v.cut
  simp only [Functor.map_comp, Category.assoc, sq, ← edge,
    Iso.hom_inv_id_assoc]
  rw [← Category.assoc (p.map (u.hom.app b)), cancel, Category.id_comp]

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

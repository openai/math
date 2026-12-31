module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneExposure
public import OAI.NumberTheory.Langlands.DG.Graph.Dap

/-! # A window from a shadow roll to the genuine row -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Roll
open DG CategoryTheory Filter

variable {G H : Graph} {T A : Type} [SmallCategory T] [SmallCategory A]

/-- A shadow roll `W` is defined even at seeds not literally realized
in a given row; at those that are realized, it just gives the
values and arrows for that row. (We allow isomorphic values.) -/
structure Window (d : G.Dap H) (W : Roll G T A) (r : Roll H T A) where
  live {v t} (a) : W.live v t → r.live (d.obj v a) t
  iso (v) (a) (t) : r.obj (d.obj v a) t ≅ W.obj v t
  map (v) (a) {t u} (f : t ⟶ u) :
    r.map _ f ≫ (iso v a u).hom = (iso v a t).hom ≫ W.map v f
  stroke {v w} (e : G.edge v w) (h a b t) :
    r.stroke (d.map e h a b) t ≫ (iso w b t).hom =
      (iso v a t).hom ≫ W.stroke e t

namespace Window
variable {d : G.Dap H} {W : Roll G T A} {r : Roll H T A} (z : Window d W r)

def post {B : Type} [SmallCategory B] (F : A ⥤ B) :
    Window d (W.post F) (r.post F) where
  live a := z.live a
  iso v a t := F.mapIso (z.iso v a t)
  map v a {_ _} f := (F.map_comp ..).symm.trans
    ((congrArg F.map (z.map v a f)).trans (F.map_comp ..))
  stroke e h a b t := (F.map_comp ..).symm.trans
    ((congrArg F.map (z.stroke e h a b t)).trans (F.map_comp ..))

variable {x : G.Rep (T ⥤ A)} {y : H.Rep (T ⥤ A)} (g : d.Gloss x y)
  (q : r.Frame y)

/-- Cellwise identification through a window. -/
def pane (v) (a : d.ok v) (t) (h : W.live v t) :
    (x.obj v).obj t ≅ W.obj v t :=
  ((g.iso v a).app t) ≪≫ (q.vertex _).iso _ (z.live a h) ≪≫ z.iso v a t

theorem pane_map (v) (a) {t u} (f : t ⟶ u) (p : W.live v t) (l : W.live v u) :
    (x.obj v).map f ≫ (z.pane g q v a u l).hom =
      (z.pane g q v a t p).hom ≫ W.map v f := by
  simp only [pane, Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [NatTrans.naturality_assoc,
    (q.vertex _).naturality_assoc f (z.live a p), z.map]

theorem pane_stroke {v w} (e : G.edge v w) (h : d.has e) (a b t)
    (p : W.live v t) (l : W.live w t) :
    (x.map e).app t ≫ (z.pane g q w b t l).hom =
      (z.pane g q v a t p).hom ≫ W.stroke e t := by
  have k := NatTrans.congr_app (g.nat e h a b) t
  simp only [NatTrans.comp_app] at k
  simp only [pane, Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [← Category.assoc, k, Category.assoc,
    q.naturality_assoc _ _ (z.live a p), z.stroke]

end Window

variable {I : Type} {l : Filter I} {C : I → Type} [∀ i, SmallCategory (C i)]
  [∀ i, Limits.HasZeroMorphisms (C i)]
  {S : I → Graph} {d : ∀ i, G.Dap (S i)}
  {W : ∀ i, Roll G T (C i)} {r : ∀ i, Roll (S i) T (C i)}
  {x : ∀ i, G.Rep (T ⥤ C i)} {y : ∀ i, (S i).Rep (T ⥤ C i)}

theorem Window.glimmers
    (a : Graph.Dap.Total l d)
    (z : ∀ i, Window (d i) (W i) (r i))
    (g : ∀ i, (d i).Gloss (x i) (y i))
    (q : ∀ᶠ i in l, Nonempty ((r i).Frame (y i))) {p}
    (k : ∀ v t, p v t → ∀ᶠ i in l, (W i).live v t) :
    Glimmers l (fun i => (full (x i)).strip p) (fun i => (W i).strip p) := by
  refine Glimmers.of_partial _
    (fun c => ((a.ok c.seed).and (k _ _ c.live)).and q)
    (fun i _ h => (z i).pane (g i) h.2.some _ h.1.1 _ h.1.2) ?_
  intro v w e
  cases e with
  | map f => exact .of_forall fun i h j =>
      (z i).pane_map (g i) h.2.some _ h.1.1 f h.1.2 j.1.2
  | stroke e => exact (a.has e).mono fun i u h j =>
      (z i).pane_stroke (g i) h.2.some e u _ _ _ h.1.2 j.1.2

end OAI.NumberTheory.Langlands.LatticeModifications.Roll

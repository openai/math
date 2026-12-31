module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cloth.Spread

/-! # Sheet calculus -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG

variable {M : Type} {X W Z X' W' Z' : DGCat.{0}} {G : Graph} {T : Type} [SmallCategory T]

lemma Cloth.ext {a b : Cloth G T M Z} (row : ∀ v x, a.row v x = b.row v x)
    (thread : ∀ v {x y} (f : x ⟶ y), a.thread v f ≍ b.thread v f)
    (wire : ∀ {v w} (e : G.edge v w) x, a.wire e x ≍ b.wire e x) : a = b := by
  obtain ⟨r,t,w⟩ := a
  obtain ⟨s,u,z⟩ := b
  have p : r = s := funext fun v => funext (row v)
  cases p
  have q : @t = @u := by funext; exact eq_of_heq (thread _ _)
  have h : @w = @z := by funext; exact eq_of_heq (wire _ _)
  cases q
  cases h
  rfl

abbrev before (F : W'.Obj ⥤ W.Obj) (p : T ⥤ W.Obj ⥤ Z.Obj) :
    T ⥤ W'.Obj ⥤ Z.Obj :=
  p ⋙ (Functor.whiskeringLeft _ _ _).obj F

abbrev after (p : T ⥤ W.Obj ⥤ Z.Obj) (F : Z.Obj ⥤ Z'.Obj) :
    T ⥤ W.Obj ⥤ Z'.Obj :=
  p ⋙ (Functor.whiskeringRight _ _ _).obj F


end OAI.NumberTheory.Langlands.LatticeModifications.Cache

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick
open _root_.CategoryTheory Filter DG

variable {M : Type} {X W Z X' W' Z' : DGCat.{0}} {G : Graph} {T : Type} [SmallCategory T]
variable (a : Nick M X W) (g : G.Rep X.Obj) (p : T ⥤ W.Obj ⥤ Z.Obj)

attribute [local irreducible] DGCat.instCategoryObj

lemma sheet_after (F : Z.Obj ⥤ Z'.Obj) :
    a.sheet g (after p F) = (a.sheet g p).post F := rfl

lemma sheet_post (F : Enh W W') (q : T ⥤ W'.Obj ⥤ Z.Obj) :
    (a.post F).sheet g q = a.sheet g (before F.h q) := by
  refine Cloth.ext (fun v x => ?_) (fun _ _ _ _ => HEq.rfl) (fun e x => ?_)
  · exact congrArg (fun r => Row.map r (q.obj x)) (a.eval_post F _)
  · exact heq_of_eq (congrArg (q.obj x).map (F.comp_h_map a.src (g.map e)))

lemma sheet_pre (F : Enh X' X) (g : G.Rep X'.Obj) :
    (a.pre F).sheet g p = a.sheet (g.post F.h) p := by
  refine Cloth.ext (fun v x => ?_) (fun _ _ _ _ => HEq.rfl) (fun e x => ?_)
  · exact congrArg (fun r => Row.map r (p.obj x)) (a.eval_pre F _)
  · exact heq_of_eq (congrArg (p.obj x).map (a.src.comp_h_map F (g.map e)))


lemma sheet_family (a : Nick M X W) (b : Nick M X' W)
    (g : G.Rep X.Obj) (h : G.Rep X'.Obj)
    (i : ∀ v, a.eval (g.obj v) ≅ b.eval (h.obj v))
    (wire : ∀ {v w} (e : G.edge v w),
      a.src.h.map (g.map e) ≫ (i w).hom.src = (i v).hom.src ≫ b.src.h.map (h.map e)) :
    (a.sheet g p).Equal (b.sheet h p) := by
  refine ⟨⟨fun v x => Row.mapIso (i v) (p.obj x),
    fun v _ _ f => ((p.map f).naturality (i v).hom.src).symm, fun e x => ?_⟩⟩
  have E := congrArg (p.obj x).map (wire e)
  rw [Functor.map_comp, Functor.map_comp] at E
  exact E

lemma sheet_iso {a b : Nick M X W} (i : a ≅ b) :
    (a.sheet g p).Equal (b.sheet g p) :=
  sheet_family p a b g g (fun _ => evalIso i _) (fun e => (natH i.hom.src).naturality (g.map e))

lemma sheet_rep {g h : G.Rep X.Obj} (i : g ≅ h) :
    (a.sheet g p).Equal (a.sheet h p) := by
  refine sheet_family p a a g h
    (fun v => a.plays.mapIso (Graph.Rep.isoAt i v)) (fun e => ?_)
  have E := congrArg a.src.h.map (i.hom.naturality e)
  rw [Functor.map_comp, Functor.map_comp] at E
  exact E


lemma sheet_panel {p q : T ⥤ W.Obj ⥤ Z.Obj} (i : p ≅ q) :
    (a.sheet g p).Equal (a.sheet g q) :=
  ⟨⟨fun _ x => Row.moveIso _ (i.app x),
    fun _ _ _ f => NatTrans.congr_app (i.hom.naturality f) _,
    fun _ x => (i.hom.app x).naturality _⟩⟩

lemma sheet_holds (l : Filter T) {v w} (e : G.edge v w) (h : IsIso (g.map e)) :
    (a.sheet g p).Holds l e :=
  Eventually.of_forall fun x =>
    ⟨Row.mapIso (a.plays.mapIso (asIso (g.map e))) (p.obj x), rfl⟩

variable {C : Type} [SmallCategory C] [Preadditive C]

def rootVia [∀ x, (p.obj x).Additive]
    (B : G.Rep C) (F : C ⥤ W.Obj) [F.Additive] (i : g.post a.src.h ≅ B.post F) :
    (a.sheet g p).Root B where
  map f x := (p.obj x).map (i.hom.app _ ≫ F.map f ≫ i.inv.app _)
  thread _ _ _ h := ((p.map h).naturality _).symm
  wire {v w} e x := by
    have E : i.hom.app v ≫ F.map (B.map e) = a.src.h.map (g.map e) ≫ i.hom.app w :=
      (i.hom.naturality e).symm
    rw [← Category.assoc, E, Category.assoc]
    rw [show i.hom.app w ≫ i.inv.app w = 𝟙 _ from (Graph.Rep.isoAt i w).hom_inv_id,
      Category.comp_id]

  id v x := by
    rw [F.map_id, Category.id_comp,
      show i.hom.app v ≫ i.inv.app v = 𝟙 _ from (Graph.Rep.isoAt i v).hom_inv_id]
    exact (p.obj x).map_id _
  comp {v w} _ f h x := by
    rw [F.map_comp, ← (p.obj x).map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (i.inv.app w),
      show i.inv.app w ≫ i.hom.app w = 𝟙 _ from (Graph.Rep.isoAt i w).inv_hom_id,
      Category.id_comp]
  add f h x := by
    rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add, Functor.map_add]

def sheetRoot [∀ x, (p.obj x).Additive] : (a.sheet g p).Root g :=
  rootVia a g p g a.src.h (Iso.refl _)


def rootFrom [∀ x, (p.obj x).Additive]
    (B : G.Rep X'.Obj) (j : Enh X X') (q : g.post j.h ≅ B)
    (F : Enh X' W) (i : F.comp j ≅ a.src) : (a.sheet g p).Root B :=
  rootVia a g p B F.h
    (g.postIso (isoH i.symm ≪≫ eqToIso (F.comp_h j)) ≪≫ Graph.Rep.isoPost q F.h)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick

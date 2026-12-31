module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Whistles.Whistle
import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening.Shunt
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# The syntactic action rides after widening
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening

open DG _root_.CategoryTheory Graph
open scoped Ac

variable {A : Ac.{0}} [Tensor A] {C : DGCat.{0}} [Stable C]

private def leg (s : Performance C A) (a : A) : C.triCat ⥤ C.triCat where
  obj x := s.action x a
  map f := s.action.map f (aid a)
  map_id x := s.action.map_aid x a
  map_comp _ _ := (s.action.right a).map_seq _ _

private lemma lexact (s : Performance C A) (a : A) :
    TriCat.Exact (leg s a) := by
  have eq : leg s a = (s.actor a).h :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
      change _ = 𝟙 _ ≫ (s.actor a).h.map f ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      exact s.actor_map a f)
  rw [eq]
  exact (s.actor a).exact
private def toIso {X Y : C.triCat.ac} (i : IsoA X Y) :
    (show C.Obj from X) ≅ (show C.Obj from Y) :=
  ⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩

private def step (s : Performance C A) {a b} (f : Mor a b) : leg s a ⟶ leg s b where
  app _ := s.action.map (aid _) f
  naturality _ _ g := (s.action.rightAT f).natural g

variable {ι : Type} {L : Lab ι} {G : Graph} {S T : Bedplate L G}
    {r : ℝ} {θ : S.C ⟶ T.C} {w : A → ℝ} {k : G.Carriage A}
    {s : Performance S.C A} {t : Performance T.C A}

lemma rides (h : S.Widening T r θ) (f : S.Whistles w k s) (g : T.Whistles w k t) :
    k.Rides (S.gen.post θ.h).trace t.action := by
  obtain ⟨u, ue, _⟩ := f.rides
  obtain ⟨v, ve, vp⟩ := g.rides
  let X := S.gen
  let Z := T.gen
  let Y := S.gen.post θ.h
  let I (x a) : (leg s a).obj (X.obj x) ≅ X.obj (k.sit x a) := toIso (u x a)
  let J (x a) : (leg t a).obj (Z.obj x) ≅ Z.obj (k.sit x a) := toIso (v x a)

  obtain ⟨q, p⟩ := h.pinned
  change Z ⟶ Y at q
  have JE {x y} (l : G.edge x y) (a) :
      (leg t a).map (Z.map l) ≫ (J y a).hom = (J x a).hom ≫ Z.map (k.edge l a) :=
    ve l a
  have JP x {a b} (l : Mor a b) :
      (step t l).app _ ≫ (J x b).hom = (J x a).hom ≫ Z.map (k.push x l) :=
    vp x l
  have ex x a : ∃ i : (leg t a).obj (Y.obj x) ≅ Y.obj (k.sit x a),
      (leg t a).map (q.app x) ≫ i.hom = (J x a).hom ≫ q.app _ :=
    h.shunt p (lexact s a) (lexact t a) (I x a) (J x a)
      (fun l => ⟨_, ue l a, JE l a⟩)
      (fun _ hz => (f.factor a hz).charge) (fun _ hz => (g.factor a hz).charge)
  choose i e using ex
  refine ⟨fun x a => acIso (i x a), ?_, ?_⟩
  · intro x y l a
    change (leg t a).map (Y.map l) ≫ (i y a).hom = (i x a).hom ≫ Y.map (k.edge l a)
    apply h.shunt_cancel p (lexact t a) (J x a)
    rw [← Category.assoc, ← Functor.map_comp, ← q.naturality, Functor.map_comp,
      Category.assoc, e, ← Category.assoc, JE, Category.assoc, q.naturality,
      ← Category.assoc, ← e, Category.assoc]
  · intro x a b l
    change (step t l).app _ ≫ (i x b).hom = (i x a).hom ≫ Y.map (k.push x l)
    apply h.shunt_cancel p (lexact t a) (J x a)
    rw [← Category.assoc, (step t l).naturality, Category.assoc, e,
      ← Category.assoc, JP, Category.assoc, q.naturality, ← Category.assoc,
      ← e, Category.assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening

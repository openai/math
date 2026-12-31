module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse.Sky
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-!
# An equivalence criterion for expanding edges

Via the method of Scene.dense; here with entry rather than literal crop.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse

open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {U : Studio ι} {Y : Mint U.heart}

@[expose]
def Coupons (S : U.Expanse Y) (L : Lab ι) (m : Seal.Mode) :=
  ∀ {i j} (e : S.edge i j), (∃ f, S.includeEdge f = e) ∨
    ∃ (k : U.seed.Obj) (d : U.seed.edge j k) (n : U.seed.edge i k),
      IsIso (((U.stage L).gen m).map d) ∧
      S.showEdge e ≫ (U.shadow Y).map d = (U.shadow Y).map n

private lemma rep_iso {G : Graph} {C : Type} [Category C] {V W : G.Rep C}
    (e : V ≅ W) {i j} (d : G.edge i j) (h : IsIso (V.map d)) :
    IsIso (W.map d) := by
  have eq : W.map d =
      (Graph.Rep.isoAt e i).inv ≫ V.map d ≫ (Graph.Rep.isoAt e j).hom :=
    (Graph.Rep.isoAt e i).eq_inv_comp.mpr (e.hom.naturality d).symm
  rw [eq]
  infer_instance

variable {S : U.Expanse Y} {m : Seal.Mode} {b : ℕ} {r : ℝ}

private lemma lift_comp {C D : Type} [Category C] [Category D]
    {G : Graph} {X : G.Rep C} {Y : G.Rep D} {F : C ⥤ D}
    (a : X.post F ≅ Y) {i j k} (e : G.edge i j) (d : G.edge j k) (n : G.edge i k)
    (h : Y.map e ≫ Y.map d = Y.map n) :
    F.map (X.map e ≫ X.map d) = F.map (X.map n) := by
  apply (cancel_mono (Graph.Rep.isoAt a k).hom).mp
  rw [Functor.map_comp]
  change ((X.post F).map e ≫ (X.post F).map d) ≫ a.hom.app k =
    (X.post F).map n ≫ a.hom.app k
  rw [Category.assoc, a.hom.naturality, a.hom.naturality_assoc, a.hom.naturality, h]

private lemma fraction {G : Graph} {C : Type} [Category C] [Preadditive C]
    (X : G.Rep C) {i j k} (d : G.edge j k) (n : G.edge i k) [IsIso (X.map d)]
    {f : X.obj i ⟶ X.obj j} (h : f ≫ X.map d = X.map n) : X.Span f := by
  rw [(IsIso.eq_comp_inv _).mpr h]
  exact .comp (.edge n) (Graph.Rep.Span.edge d).inverse

lemma Coupons.resolves {L} (h : S.Coupons L m) (a : S.Earned m L b r) :
    (S.gen m).Resolves S.incl := by
  apply Graph.Rep.resolves_of (S.gen m) S.incl (fun i => i) (fun _ => .refl _)
    (fun _ => .id _) (fun _ => .id _)
  intro i j e
  change (S.restricted m).Span (𝟙 ((S.gen m).obj i) ≫ (S.gen m).map e ≫ 𝟙 ((S.gen m).obj j))
  erw [Category.id_comp, Category.comp_id]
  rcases h e with ⟨f,rfl⟩ | ⟨k,d,n,u,s⟩
  · exact .edge f
  let t := (a.pass le_rfl).some
  have : IsIso ((S.restricted m).map d) := rep_iso t d (by
    change IsIso ((S.enter m L m).h.map _)
    infer_instance)
  let x := a.frame.some
  rw [← S.show_include d, ← S.show_include n] at s
  have w : (S.gen m).map e ≫ (S.gen m).map (S.includeEdge d)
      = (S.gen m).map (S.includeEdge n) := by
    apply a.faithful
    exact lift_comp x _ _ _ s
  exact fraction (S.restricted m) d n w

lemma Coupons.iso [CanvasLaw] (h : S.Coupons U.test.cone m)
    (v : U.Valid U.test.cone b) (y : Y.Good r) :
    IsIso (S.enter m U.test.cone m) := by
  have a := (S.transfer m v y le_rfl).1
  have := (a.shows (Scene.tube_nonempty _).choose_spec).reflectsIsomorphisms
  obtain ⟨g,⟨i⟩,⟨j⟩⟩ := (h.resolves (S.earned m v y)).complete _ _ a.gen.some
    ((v.tiny m).faithful a.runs)
  exact v.ready.iso_of_split (S.ready v y) S.incl a g i j

end OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse

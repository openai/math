module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenHem
public import OAI.NumberTheory.Langlands.BUP.Issue
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Ultraproduct transfer of hemmed representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory DG TriCat LatticeModifications.Widen Filter

lemma TriCat.tri.cuffed_iff {C : TriCat} {X Y Z : C} {b : Z ⟶ X} {q : X ⟶ Y}
    (t : C.tri b q) : Cuffed q ↔ C.ext Y X Z := by
  constructor
  · rintro ⟨_, _, _, _, _, _, k, l, _, _⟩
    obtain ⟨i, _⟩ := l.fiber_iso t
    exact k.ext.of_iso (.refl _) (.refl _) i
  · rintro ⟨_, _, k⟩
    exact ⟨_, _, _, _, _, _, k, t, rfl, rfl⟩

namespace BUP

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {K : BUP U C} {D : TriCat.{0}}

lemma EventuallyExact.cuffed {F : K.pre.Obj ⥤ D}
    (s : K.EventuallyExact F) {X Y : K.pre.Obj} {q : X ⟶ Y}
    (h : ∀ᶠ i in U.f, Cuffed (C := (C i).triCat) ((K.eval i).h.map q)) :
    Cuffed (F.map q) := by
  let := s.stable
  obtain ⟨Z, b, t⟩ := K.pre.triCat.fiber q
  apply (s.exact t).cuffed_iff.mpr
  apply s.obj_ext
  filter_upwards [h] with i hi
  exact ((K.eval i).exact t).cuffed_iff.mp hi

variable {G : Graph}

lemma EventuallyExact.hem {E : DGCat.{0}} [Stable E] {F : K.pre.Obj ⥤ E.Obj}
    (s : K.EventuallyExact (D := E.triCat) F)
    {X Y : G.Rep K.pre.Obj}
    (h : ∀ᶠ i in U.f, Hem (X.post (K.eval i).h) (Y.post (K.eval i).h)) :
    Hem (X.post F) (Y.post F) := by
  let : ∀ i, Nonempty (X.post (K.eval i).h ⟶ Y.post (K.eval i).h) :=
    fun _ => ⟨⟨fun _ => 0, fun _ => by simp⟩⟩
  obtain ⟨u, hu⟩ := assemble_family
    (p := fun i (t : X.post (K.eval i).h ⟶ Y.post (K.eval i).h) =>
      ∀ v, Cuffed (C := (C i).triCat) (t.app v)) h
  let q : X ⟶ Y := {
    app v := K.hom (fun i => (u i).app v)
    naturality e := K.pre_hom_ext (fun i => by
      erw [Functor.map_comp, Functor.map_comp, eval_hom, eval_hom]
      exact (u i).naturality e) }
  refine ⟨(Graph.Rep.postF F).map q, fun v => s.cuffed (q := q.app v) ?_⟩
  filter_upwards [hu] with i hi
  dsimp only [q]
  erw [eval_hom]
  exact hi v

lemma Issues.hem {x y : ∀ i, G.Rep (C i).Obj} {X Y : G.Rep K.cat.Obj}
    (a : K.Issues x X) (b : K.Issues y Y) (v : K.Valid) (t : K.Thin)
    (h : ∀ᶠ i in U.f, Hem (x i) (y i)) : Hem X Y := by
  obtain ⟨X', hx, ⟨j⟩⟩ := a
  obtain ⟨Y', hy, ⟨k⟩⟩ := b
  apply Hem.of_iso _ j k
  apply (v.evExact t).hem
  filter_upwards [h] with i hi
  exact hi.of_iso (hx i).some.symm (hy i).some.symm

end BUP

end OAI.NumberTheory.Langlands

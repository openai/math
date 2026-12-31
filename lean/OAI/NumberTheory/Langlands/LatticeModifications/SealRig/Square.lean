module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Recipe
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Mono
import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Rich
import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.TileDisk
import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Disk
import OAI.NumberTheory.Langlands.DG.MoritaTensor
import OAI.NumberTheory.Langlands.DG.MoritaProof
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG


/-!
Square dictionary. The stable pushout attaching the cells can be read
literally as such even without allowing the convention of pushout by
presentations: there is an actual strictly commuting square of enhanced
functors with the enhanced pushout property.
-/

/-- A pushout square of enhanced functors, in the following model:

* one leg an embedding on bars (so restriction on mapping out is a fibration);
* map from ordinary pushout of bars induces quasi-equivalence on mapping
  into any stable category.
-/
def IsSquare {A B C D : DGCat.{0}}
    (t : A.bar ⟶ B.bar) (l : A.bar ⟶ C.bar) (r : B.bar ⟶ D.bar) (b : C.bar ⟶ D.bar) : Prop :=
  t ≫ r = l ≫ b ∧ t.Mono ∧ ∃ (E : Shape) (j : B.bar ⟶ E) (k : C.bar ⟶ E) (s : E ⟶ D.bar),
    IsPushout t l j k ∧ j ≫ s = r ∧ k ≫ s = b ∧ s.Morita

/-- Freely attaching Y along X → C, yielding D.

There is a pushout square of enhanced functors between stable categories,
with top edge a free stable model of X → Y. -/
def ViaSquare {X Y : Shape} {C D : DGCat.{0}}
    (i : X ⟶ Y) (f : X ⟶ C.bar) (g : Y ⟶ D.bar) (b : C.bar ⟶ D.bar) : Prop :=
  ∃ (A B : DGCat.{0}) (u : X ⟶ A.bar) (v : Y ⟶ B.bar)
    (t : A.bar ⟶ B.bar) (l : A.bar ⟶ C.bar) (r : B.bar ⟶ D.bar),
    Stable A ∧ Stable B ∧ Free u ∧ Free v ∧ u ≫ t = i ≫ v ∧ u ≫ l = f ∧ v ≫ r = g ∧
      IsSquare t l r b

open SealCell

attribute [local instance] DG.hasColimits_shape

variable {X Y Z : Shape}

theorem comp_mono {f : X ⟶ Y} {g : Y ⟶ Z} (m : f.Mono) (n : g.Mono) :
    (f ≫ g).Mono :=
  ⟨n.1.comp m.1, fun _ _ => (n.2 _ _).comp (m.2 _ _)⟩

theorem Free.comp {f : X ⟶ Y} {g : Y ⟶ Z} (m : Free f) (n : Free g) :
    Free (f ≫ g) :=
  ⟨comp_mono m.1 n.1,n.2.comp m.2⟩

private abbrev empty (T : Shape) : Site T where
  I := Empty
  A := Empty.elim
  B := Empty.elim
  tile := fun i => i.elim
  ok := fun i => i.elim
  free := Free

private theorem ext {f : X ⟶ Y} (h : Free f)
    {C : DGCat.{0}} [Stable C] (r : X ⟶ C.bar) : ∃ g, f ≫ g = r := by
  obtain ⟨y,e⟩ := (h.triv C).obj_surjective (run r)
  change GermFamily.along f y = _ at e
  exact ⟨key y,by rw [← key_pull,e,key_run]⟩

private theorem ofBuilt {f : X ⟶ Y} (h : (empty Y).Built f (𝟙 _))
    (l : ∀ (C : DGCat.{0}) [Stable C] (r : X ⟶ C.bar), ∃ g, f ≫ g = r) : Free f := by
  refine ⟨(Gloss.mono_iff _).mpr fun C _ _ => l C, fun C _ => ⟨?_,⟨?_⟩⟩⟩
  · intro x y n
    have d (n) : disk f x y n :=
      h.disk_lift x y (fun _ _ _ h _ => disk_triv (Free.triv h C) _ _) (fun i => Empty.elim i)
    refine ⟨?_,Chain.DiskLift.surj_h (d _)⟩
    rw [← sub_add_cancel n 1]
    exact Chain.DiskLift.inj_h (d _)
  · intro x
    obtain ⟨r,e⟩ := l C (key x)
    refine ⟨run r,⟨eqToIso (key_inj ?_)⟩⟩
    change key (GermFamily.along f (run r)) = key x
    rw [key_pull,key_run,e]

theorem Free.ofIso (i : X ≅ Y) : Free i.hom :=
  ofBuilt ((empty Y).built_iso _ _) (fun _ _ r => ⟨_,i.hom_inv_id_assoc r⟩)

private theorem cobase {i : X ⟶ Y} (h : Free i) (f : X ⟶ Z) :
    Free (pushout.inr i f) := by
  apply ofBuilt
  · intro T p hp b _ a ha
    obtain ⟨z,w,e⟩ := hp i h (pushout.inl _ _ ≫ b) (p.pull f a) (by
      rw [p.w,ha,← Category.assoc,← Category.assoc,pushout.condition])
    obtain ⟨u,g,k⟩ := Site.glue_span p i f w
    exact ⟨u,k,pushout.hom_ext (by rw [← p.w,g,e]) (by rw [← p.w,k,ha])⟩
  · intro C _ r
    obtain ⟨g,e⟩ := ext h (f ≫ r)
    exact ⟨pushout.desc g r e,pushout.inr_desc ..⟩

private theorem factor (i : X ⟶ Y) (m : i.Mono) (u : X ⟶ Z) (h : Free u) :
    ∃ (W : Shape) (v : Y ⟶ W) (p : Z ⟶ W), IsPushout i u v p ∧ Free v ∧ p.Mono := by
  have k := (IsPushout.of_hasPushout u i).flip
  refine ⟨_,_,_,k,cobase h i,(Gloss.mono_iff _).mpr fun C _ z r => ?_⟩
  obtain ⟨g,e⟩ := (Gloss.mono_iff _).mp m C z (u ≫ r)
  exact ⟨k.desc g r e,k.inr_desc ..⟩

private theorem takeHull (X : Shape) :
    ∃ (A : DGCat.{0}) (u : X ⟶ A.bar), Stable A ∧ Free u := by
  have := moritaLawProof
  exact ⟨X.hull,key X.ι,inferInstance,X.hull_mono,X.hull_morita⟩

variable {C D : DGCat.{0}}

/-- Interpret the stable pushout by presentations as a literal enhanced square. -/
theorem viaSquare [Stable C] [Stable D] {i : X ⟶ Y} (m : i.Mono)
    {f : X ⟶ C.bar} {g : Y ⟶ Z} {b : C.bar ⟶ Z} (base : IsPushout i f g b)
    {k : Z ⟶ D.bar} (h : Free k) :
    ViaSquare i f (g ≫ k) (b ≫ k) := by
  -- Factor via hull of X and cobase change of i
  obtain ⟨A,u,_,hu⟩ := takeHull X
  obtain ⟨l,rfl⟩ := ext hu f
  obtain ⟨W,v,p,top,hv,mp⟩ := factor i m u hu
  obtain ⟨r,eg,w⟩ := top.exists_desc g (l ≫ b) ((base.w).trans (Category.assoc ..))
  subst g
  have bot : IsPushout p l r b := base.of_top w top

  -- Paste on hull of W
  obtain ⟨B,t,_,ht⟩ := takeHull W
  have right := IsPushout.of_hasPushout t r
  obtain ⟨s,rfl⟩ := ext (cobase ht r) k
  have hs : s.Morita := h.2.outer (cobase ht r).2
  have whole := bot.paste_horiz right
  refine ⟨_,_,u,v ≫ t,p ≫ t,l,pushout.inl _ _ ≫ s,
    inferInstance,inferInstance,hu,hv.comp ht,?_,rfl,?_,?_,comp_mono mp ht.1,
    _,_,_,s,whole,rfl,Category.assoc ..,hs⟩
  · rw [← Category.assoc,← top.w, Category.assoc]
  · rw [Category.assoc,← Category.assoc t,right.w,Category.assoc,Category.assoc]
  · rw [← Category.assoc,whole.w, Category.assoc,Category.assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig

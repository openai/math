module

public import OAI.NumberTheory.Langlands.TriCat.TriAPI
public import OAI.NumberTheory.Langlands.VerdierDef
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-!
# Criteria for fractions

For exact functors between triangle categories (on the homotopy category
level), the roof condition in either orientation implies that in the other,
and forces cancellations on both sides.
-/

open CategoryTheory Limits

section
variable {A : Type*} {B : Type*} [Category* A] [Category* B] (q : A ⥤ B)

/-- Every arrow in the image is represented by a roof. -/
def HasRoofs : Prop :=
  ∀ ⦃X Y⦄ (f : q.obj X ⟶ q.obj Y),
    ∃ (Z : A) (s : Z ⟶ X) (g : Z ⟶ Y), IsIso (q.map s) ∧ q.map s ≫ f = q.map g

/-- Every arrow in the image is represented by a cospan. -/
def HasCospans : Prop :=
  ∀ ⦃X Y⦄ (f : q.obj X ⟶ q.obj Y),
    ∃ (Z : A) (t : Y ⟶ Z) (g : X ⟶ Z), IsIso (q.map t) ∧ f ≫ q.map t = q.map g

end

variable {A : TriCat} {B : TriCat} {C : TriCat} {q : A ⥤ B}

theorem HasRoofs.cospans (h : HasRoofs q) (ex : TriCat.Exact q) :
    HasCospans q := by
  intro X Y f
  obtain ⟨Z,s,g,is,e⟩ := h f
  obtain ⟨K,i,T⟩ := A.fiber s
  obtain ⟨W,t,U⟩ := A.cone (i ≫ g)
  obtain ⟨k,hk⟩ := T.desc (k := g ≫ t) (by rw [← Category.assoc, U.comp])
  refine ⟨W,t,k,(ex U).iso₂ ?_, ?_⟩
  · exact (ex T).iso₂_iff.mp is
  · rw [← cancel_epi (q.map s),← Category.assoc,e,← q.map_comp,← q.map_comp,hk]

theorem HasCospans.roofs (h : HasCospans q) (ex : TriCat.Exact q) :
    HasRoofs q := by
  intro X Y f
  obtain ⟨Z,t,g,it,e⟩ := h f
  obtain ⟨K,i,T⟩ := A.cone t
  obtain ⟨W,s,U⟩ := A.fiber (g ≫ i)
  obtain ⟨k,hk⟩ := T.lift (k := s ≫ g) (by rw [Category.assoc, U.comp])
  refine ⟨W,s,k,(ex U).iso₁ ((ex T).iso₁_iff.mp it), ?_⟩
  rw [← cancel_mono (q.map t),Category.assoc,e,← q.map_comp,← q.map_comp,hk]

theorem HasRoofs.kill (h : HasRoofs q) (ex : TriCat.Exact q)
    {X Y} (f : X ⟶ Y) (e : q.map f = 0) :
    ∃ (Z : A) (s : Z ⟶ X), IsIso (q.map s) ∧ s ≫ f = 0 := by
  obtain ⟨K,i,T⟩ := A.fiber f
  obtain ⟨j,hj⟩ := (ex T).zero_iff.2.mp e
  obtain ⟨Z,s,g,is,hg⟩ := h j
  refine ⟨Z,g ≫ i, ?_, by rw [Category.assoc,T.comp,comp_zero]⟩
  rwa [q.map_comp,← hg,Category.assoc,hj,Category.comp_id]

theorem HasCospans.kill (h : HasCospans q) (ex : TriCat.Exact q)
    {X Y} (f : X ⟶ Y) (e : q.map f = 0) :
    ∃ (Z : A) (t : Y ⟶ Z), IsIso (q.map t) ∧ f ≫ t = 0 := by
  obtain ⟨K,i,T⟩ := A.cone f
  obtain ⟨j,hj⟩ := (ex T).zero_iff.1.mp e
  obtain ⟨Z,t,g,it,hg⟩ := h j
  refine ⟨Z,i ≫ g, ?_, by rw [← Category.assoc,T.comp,zero_comp]⟩
  rwa [q.map_comp,← hg,← Category.assoc,hj,Category.id_comp]

theorem HasRoofs.fractions [q.Additive] {neg : A → Prop} (h : HasRoofs q)
    (ex : TriCat.Exact q) (ker : ∀ X, IsZero (q.obj X) ↔ neg X)
    (ess : q.EssSurj) : Fractions neg q where
  essSurj := ess
  isZero_iff := ker
  roof := h
  cospan := h.cospans ex
  cancel_src {X Y f g} e := by
    obtain ⟨Z,s,is,hs⟩ := h.kill ex (f-g) (by simp [e])
    exact ⟨Z,s,is,by simpa [Preadditive.comp_sub,sub_eq_zero] using hs⟩
  cancel_tgt {X Y f g} e := by
    obtain ⟨Z,t,it,ht⟩ := (h.cospans ex).kill ex (f-g) (by simp [e])
    exact ⟨Z,t,it,by simpa [Preadditive.sub_comp,sub_eq_zero] using ht⟩

/-! ## Comparison -/

open TriCat

theorem TriCat.Exact.reflect_isIso_of_isZero (ex : Exact q) (r : ∀ X, IsZero (q.obj X) → IsZero X)
    {X Y} (f : X ⟶ Y) (hf : IsIso (q.map f)) : IsIso f := by
  obtain ⟨Z,g,T⟩ := A.cone f
  exact T.iso₁ (r _ ((ex T).iso₁_iff.mp hf))

theorem TriCat.Exact.faithful_of_reflects [q.Additive] [q.Full]
    (ex : Exact q) (r : ∀ X, IsZero (q.obj X) → IsZero X) : q.Faithful where
  map_injective := by
    intro X Y f g e
    rw [← sub_eq_zero]
    obtain ⟨Z,t,T⟩ := A.cone (f - g)
    obtain ⟨k,hk⟩ := (ex T).zero_iff.1.mp (by simp [e])
    obtain ⟨k,rfl⟩ := q.map_surjective k
    have := ex.reflect_isIso_of_isZero r (t ≫ k) (by rw [q.map_comp,hk]; infer_instance)
    rw [← cancel_mono (t ≫ k),← Category.assoc,T.comp,zero_comp,zero_comp]

variable {neg : A → Prop}

theorem Fractions.equivalence (h : Fractions neg q)
    (F : B ⥤ C) [F.Additive] (ex : Exact F)
    (k : Fractions neg (q ⋙ F)) : F.IsEquivalence := by
  have r X (e : IsZero (F.obj X)) : IsZero X := by
    obtain ⟨X,⟨i⟩⟩ := h.essSurj.mem_essImage X
    apply IsZero.of_iso _ i.symm
    exact h.isZero_iff.mpr (k.isZero_iff.mp (e.of_iso (F.mapIso i)))
  have : F.Full := by
    constructor
    intro X Y f
    obtain ⟨X,⟨i⟩⟩ := h.essSurj.mem_essImage X
    obtain ⟨Y,⟨j⟩⟩ := h.essSurj.mem_essImage Y
    obtain ⟨Z,s,g,is,hg⟩ := k.roof (F.map i.hom ≫ f ≫ F.map j.inv)
    change F.map (q.map s) ≫ F.map i.hom ≫ f ≫ F.map j.inv = F.map (q.map g) at hg
    have := ex.reflect_isIso_of_isZero r (q.map s) is
    refine ⟨i.inv ≫ inv (q.map s) ≫ q.map g ≫ j.hom, ?_⟩
    simp [← hg, Category.assoc]
  have := ex.faithful_of_reflects r
  have : F.EssSurj := by
    constructor
    intro X
    obtain ⟨x,i⟩ := k.essSurj.mem_essImage X
    exact ⟨q.obj x,i⟩
  exact {}

/-- Restriction to a full resolving subcategory. -/
theorem Fractions.restrict (h : Fractions neg q)
    (j : C ⥤ A) [j.Full] (ex : Exact (j ⋙ q)) [(j ⋙ q).Additive]
    (aug : ∀ X, ∃ (Y : C) (t : X ⟶ j.obj Y), IsIso (q.map t)) :
    Fractions (fun X => neg (j.obj X)) (j ⋙ q) := by
  have span : HasCospans (j ⋙ q) := by
    intro X Y f
    change q.obj (j.obj X) ⟶ q.obj (j.obj Y) at f
    obtain ⟨Z,t,g,it,hg⟩ := h.cospan f
    obtain ⟨Z',u,iu⟩ := aug Z
    refine ⟨Z',j.preimage (t ≫ u),j.preimage (g ≫ u),?_,?_⟩
    · rw [Functor.comp_map,j.map_preimage,q.map_comp]
      exact inferInstanceAs (IsIso (q.map t ≫ q.map u))
    · rw [Functor.comp_map,Functor.comp_map,j.map_preimage,j.map_preimage,
        q.map_comp,q.map_comp,← hg,Category.assoc]
  refine (span.roofs ex).fractions ex (fun X => h.isZero_iff (X := j.obj X)) ⟨?_⟩
  intro X
  obtain ⟨x,⟨e⟩⟩ := h.essSurj.mem_essImage X
  obtain ⟨y,t,it⟩ := aug x
  exact ⟨y,⟨(asIso (q.map t)).symm ≪≫ e⟩⟩

end OAI.NumberTheory.Langlands

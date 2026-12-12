module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceComponents

/-! # Finite coproducts -/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Surface

variable {I : Type} {X : I → Scheme.{0}} {Y : Scheme.{0}}

lemma mem_sigma (z : ↥(∐ X)) : ∃ i, z ∈ Set.range (Sigma.ι X i) := by
  obtain ⟨⟨i,x⟩, rfl⟩ := (sigmaMk X).surjective z
  exact ⟨i,x,(sigmaMk_mk ..).symm⟩

private lemma sigma_open (i : I) : IsOpenImmersion (Sigma.ι X i) :=
  (sigmaOpenCover X).map_prop i

attribute [local instance] sigma_open

lemma normal_sigma (n : ∀ i, IsNormal (X i)) : IsNormal (∐ X) := by
  intro z
  obtain ⟨i,x,rfl⟩ := mem_sigma z
  exact (normal_iff _ _).mpr (n _ _)

private lemma affine [Finite I] (f : ∐ X ⟶ Y) [∀ i, IsAffineHom (Sigma.ι X i ≫ f)] :
    IsAffineHom f := by
  refine ⟨fun U hU => ?_⟩
  let V i := (Sigma.ι X i ≫ f) ⁻¹ᵁ U
  have e : f ⁻¹ᵁ U = ⨆ i, Sigma.ι X i ''ᵁ V i := by
    refine le_antisymm (fun z hz => TopologicalSpace.Opens.mem_iSup.mpr ?_) (iSup_le ?_)
    · obtain ⟨i,x,rfl⟩ := mem_sigma z
      exact ⟨i,x,hz,rfl⟩
    · rintro i _ ⟨x,hx,rfl⟩
      exact hx
  rw [e]
  exact IsAffineOpen.iSup_of_disjoint
    (fun i => (IsAffineHom.isAffine_preimage (f := Sigma.ι X i ≫ f) _ hU).image_of_isOpenImmersion _)
    (fun i j h => (disjoint_opensRange_sigmaι _ _ _ h).mono
      (Scheme.Hom.image_le_opensRange ..) (Scheme.Hom.image_le_opensRange ..))

private lemma jointly_finite [Finite I] {A B : Type} {S : I → Type}
    [CommRing A] [CommRing B] [∀ i, CommRing (S i)] [IsNoetherianRing A]
    (g : A →+* B) (p : ∀ i, B →+* S i) (inj : ∀ a b, (∀ i, p i a = p i b) → a = b)
    (h : ∀ i, ((p i).comp g).Finite) : g.Finite := by
  let := g.toAlgebra
  let (i : I) := ((p i).comp g).toAlgebra
  have (i : I) : Module.Finite A (S i) := h i
  let j : B →ₐ[A] (∀ i, S i) := ⟨RingHom.pi p, fun _ => funext fun _ => rfl⟩
  exact Module.Finite.of_injective j.toLinearMap (fun a b h => inj a b (congrFun h))

lemma finite_sigma [Finite I] [IsLocallyNoetherian Y]
    (f : ∐ X ⟶ Y) (h : ∀ i, IsFinite (Sigma.ι X i ≫ f)) : IsFinite f := by
  have := affine f
  refine ⟨fun U hU => ?_⟩
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  refine jointly_finite _ (fun i => ((Sigma.ι X i).app (f ⁻¹ᵁ U)).hom) ?_ ?_
  · intro a b e
    refine Scheme.germOs_ext _ (fun z hz => ?_)
    obtain ⟨i,x,rfl⟩ := mem_sigma z
    apply ((Sigma.ι X i).bijective_mapOs_flat x).injective
    rw [Scheme.Hom.mapOs_germOs, Scheme.Hom.mapOs_germOs]
    exact congrArg _ (e i)
  · intro i
    exact IsFinite.finite_app (Sigma.ι X i ≫ f) U hU

lemma glue_square {S U : Scheme.{0}} {V : I → Scheme.{0}} (j : U ⟶ S) [IsOpenImmersion j]
    (f : Y ⟶ U) (u : ∀ i, V i ⟶ Y) [IsIso (Sigma.desc u)]
    (g : ∀ i, X i ⟶ S) (v : ∀ i, V i ⟶ X i)
    (sq : ∀ i, IsPullback (v i) (u i ≫ f) (g i) j) :
    ∃ a : Y ⟶ ∐ X, IsPullback a f (Sigma.desc g) j := by
  have (i : I) : IsOpenImmersion (v i) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (sq i).flip inferInstance
  let b := Sigma.desc fun i => v i ≫ Sigma.ι X i
  have : IsOpenImmersion b := by
    apply isOpenImmersion_sigmaDesc
    intro i k h
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at e
    exact h (congrArg Sigma.fst ((sigmaι_eq_iff ..).mp e.symm))
  let a := inv (Sigma.desc u) ≫ b
  have ea (i) : u i ≫ a = v i ≫ Sigma.ι X i := by
    rw [← Sigma.ι_comp_desc u i, Category.assoc]
    unfold a b
    rw [IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]

  have w : a ≫ Sigma.desc g = f ≫ j := by
    rw [← cancel_epi (Sigma.desc u)]
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, ← Category.assoc, ea, Category.assoc,
      Sigma.ι_comp_desc, (sq i).w, Category.assoc]
  refine ⟨a, (IsOpenImmersion.isPullback _ _ _ _ w ?_).flip⟩
  apply le_antisymm
  · rintro z ⟨t,h⟩
    obtain ⟨i,x,rfl⟩ := mem_sigma z
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc] at h
    obtain ⟨y, rfl, -⟩ := Scheme.exists_preimage_of_isPullback (sq i) _ _ h.symm
    exact ⟨u i y, by rw [← Scheme.Hom.comp_apply, ea, Scheme.Hom.comp_apply]⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨f y, by rw [← Scheme.Hom.comp_apply, ← w, Scheme.Hom.comp_apply]⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC.Surface

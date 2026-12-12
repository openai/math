module

public import OAI.NumberTheory.Transcendence.Geo.QC.Window
public import OAI.NumberTheory.Transcendence.Geo.QC.CompareResolution
public import OAI.NumberTheory.Transcendence.Geo.An.StalkQuot

/-!
# Comparison for closed subwindows

For models over the same window, closed immersions induce a closed
square as needed in our comparison criterion. Consequently comparison
on (some model of) projective space over polydisk windows suffices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open AlgebraicGeometry CategoryTheory

lemma RingSh.Map.exists_desc_top
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)} {T : RingSh (TopSite Z)}
    {f : C(Y,X)} (φ : RingSh.Map (TopSite.map f) R S) (h : ∀ y, Bijective (φ y))
    (i : C(Z,Y)) {k : C(Z,X)} (e : f.comp i = k) (ψ : RingSh.Map (TopSite.map k) R T) :
    ∃ r : RingSh.Map (TopSite.map i) S T,
      ∀ v, r.rawMap (φ.rawMap v) = ψ.rawMap v := by
  subst k
  let r (z : Z) := (ψ z).comp (RingEquiv.ofBijective _ (h (i z))).symm.toRingHom
  have eq (z : Z) (v : R.Raw) : r z (φ.rawMap v (i z)) = ψ.rawMap v z :=
    congrArg (ψ z) ((RingEquiv.ofBijective _ (h (i z))).symm_apply_apply _)
  refine ⟨⟨r, Sheets.map_pull_iff.mpr ?_⟩, fun v => funext fun z => eq z v⟩
  intro z u hu
  obtain ⟨a,ha⟩ := (h (i z)).2 (u (i z))
  obtain ⟨v,hv,rfl⟩ := R.sheets.exists_regAt a
  exact (ψ.regAt hv).congr ((i.continuous.continuousAt.eventually
    ((φ.regAt hv).eventuallyEq hu ha)).mono fun w hw =>
      (eq w v).symm.trans (congrArg (r w) hw))

namespace QC.Window.Model

open CommRingCat (ofHom)

variable {k : Type} [Field k] {s : (Sp k).pt ℂ}
  {X X' : Scheme.{0}} {π : X ⟶ Sp k} {π' : X' ⟶ Sp k}

lemma mapASheaf_comp {Z : Scheme.{0}} {p : Z ⟶ Sp k}
    (i : X' ⟶ X) (ei : i ≫ π = π')
    (j : X ⟶ Z) (ej : j ≫ p = π) (e : (i ≫ j) ≫ p = π')
    (v : (p.ASheaf s).Raw) :
    ((i ≫ j).mapASheaf e).rawMap v =
      (i.mapASheaf ei).rawMap ((j.mapASheaf ej).rawMap v) := by
  simpa only [Category.comp_id] using!
    i.mapASheafSq_comp (π := π') (ρ := π) (σ := p)
      (𝟙 _) (by rw [ei,Category.comp_id]) (Scheme.pt.pt_id s)
      j (𝟙 _) (by rw [ej,Category.comp_id]) (Scheme.pt.pt_id s) v

lemma pushout (i : X' ⟶ X) [IsClosedImmersion i] (ei : i ≫ π = π')
    (x' : π'.An s) (x : π.An s) (e : i.an ei x' = x)
    {D D' : Type} [CommRing D] [CommRing D']
    (r : π.ASheaf s x →+* D) (r' : π'.ASheaf s x' →+* D')
    (hr : Bijective r) (hr' : Bijective r') (u : D →+* D')
    (hu : ∀ v : (π.ASheaf s).Raw, u (r (v x)) = r' ((i.mapASheaf ei).rawMap v x')) :
    IsPushout (ofHom (r.comp (π.anOs x)))
      (ofHom (i.map𝒪.stalk' _ _ (congrArg (π.anSupport s) e)))
      (ofHom u) (ofHom (r'.comp (π'.anOs x'))) := by
  subst x
  have : IsIso (ofHom r) := (ConcreteCategory.isIso_iff_bijective _).mpr hr
  have : IsIso (ofHom r') := (ConcreteCategory.isIso_iff_bijective _).mpr hr'
  refine (i.isPushout_anOs ei x' (i.stalkMap_surjective _)).paste_horiz
    (h₁₂ := ofHom r) (v₁₃ := ofHom u) (h₂₂ := ofHom r')
    (IsPushout.of_horiz_isIso ⟨?_⟩)
  ext a
  obtain ⟨v,-,rfl⟩ := (π.ASheaf s).sheets.exists_regAt a
  exact hu v

variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B}
  {g : Sp A ⟶ Sp k} {W : Window s g σ}
  {f : X ⟶ Sp A} {f' : X' ⟶ Sp A} {hf : f ≫ g = π} {hf' : f' ≫ g = π'}
  {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
  {k₁ : C(Y, π.An s)} {k₂ : C(Y', π'.An s)}
  {R : RingSh.{0,0} (TopSite Y)} {R' : RingSh.{0,0} (TopSite Y')}
  {ρ : RingSh.Map (TopSite.map k₁) (π.ASheaf s) R}
  {ρ' : RingSh.Map (TopSite.map k₂) (π'.ASheaf s) R'}
  (M : W.Model hf ρ) (M' : W.Model hf' ρ')

include M M' in
lemma exists_closed (i : X' ⟶ X) [IsClosedImmersion i] (eq : i ≫ f = f')
    (ei : i ≫ π = π') :
    ∃ j : C(Y',Y), IsClosedEmbedding j ∧
      (∀ y', k₁ (j y') = i.an ei (k₂ y')) ∧
      ((π.anSupport s).comp k₁ ⁻¹' Set.range i ⊆ Set.range j) := by
  subst f'
  have compat (x') : i.an ei x' ∈ Set.range k₁ ↔ x' ∈ Set.range k₂ := by
    rw [M.range, M'.range, i.an_comp ei f hf]
    rfl
  choose j hj using (fun y' => (compat (k₂ y')).mpr ⟨y',rfl⟩)
  have ej : k₁ ∘ j = i.an ei ∘ k₂ := funext hj
  have emb : IsEmbedding (k₁ ∘ j) := by
    rw [ej]
    exact (i.isClosedEmbedding_an ei).isEmbedding.comp M'.emb
  have cont : Continuous j := M.emb.continuous_iff.mpr emb.continuous
  have range : k₁ ⁻¹' Set.range (i.an ei) = Set.range j := by
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨x',e⟩
      obtain ⟨y',rfl⟩ := (compat x').mp ⟨y,e.symm⟩
      exact ⟨y', M.emb.injective ((hj y').trans e)⟩
    · rintro ⟨y',rfl⟩
      exact ⟨_,(hj y').symm⟩
  have cl : IsClosed (Set.range j) :=
    range ▸ (i.isClosedEmbedding_an ei).isClosed_range.preimage k₁.continuous
  rw [i.range_an_support ei] at range
  exact ⟨⟨j,cont⟩, ⟨IsEmbedding.of_comp cont k₁.continuous emb, cl⟩, hj, range.subset⟩

theorem compare_closed [IsLocallyNoetherian X]
    (i : X' ⟶ X) [IsClosedImmersion i] (eq : i ≫ f = f')
    (h : M.Compares) : M'.Compares := by
  have ei : i ≫ π = π' := by rw [← hf, ← Category.assoc, eq, hf']
  obtain ⟨j,hj,ej,sub⟩ := M.exists_closed M' i eq ei
  obtain ⟨r,hr⟩ := ρ.exists_desc_top M.bij j (ψ := ρ'.topComp (i.mapASheaf ei))
    (e := by exact ContinuousMap.ext ej)
  refine comparison_of_closed (τ := r)
    ⟨i.isClosedEmbedding, hj, sub, fun y' => congrArg (π.anSupport s) (ej y').symm,
      fun y' => pushout i ei _ _ (ej y').symm _ _ (M.bij _) (M'.bij _) _ (fun v => congrFun (hr v) y')⟩
    eq ?_ h
  subst f'
  ext b y'
  change r y' (M.beta b (j y') ()) = M'.beta b y' ()
  rw [M.beta_apply, M'.beta_apply, mapASheaf_comp i ei f hf]
  exact congrFun (hr _) y'

end QC.Window.Model

namespace QC
open Limits

variable {k A B τ : Type} [Field k] [CommRing A] [CommRing B] [Fintype τ]
  {s : (Sp k).pt ℂ} {g : Sp A ⟶ Sp k} {σ : A →+* B} {W : Window s g σ}

lemma Window.Polydisk.noetherian (p : W.Polydisk τ) : IsNoetherianRing A := by
  have := p.smooth
  exact isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian g)

def Window.HasComparison (W : Window s g σ) {X : Scheme.{0}} (f : X ⟶ Sp A) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y)
    (i : C(Y, (f ≫ g).An s)) (R : RingSh.{0,0} (TopSite Y))
    (ρ : RingSh.Map (TopSite.map i) ((f ≫ g).ASheaf s) R)
    (M : W.Model (f := f) rfl ρ), M.Compares

theorem gaga_of_plane
    (h : ∀ {k A B τ : Type} [Field k] [CommRing A] [CommRing B] [Fintype τ]
      {s : (Sp k).pt ℂ} {g : Sp A ⟶ Sp k} {σ : A →+* B} {W : Window s g σ},
      W.Polydisk τ → ∀ (ι : Type) [Fintype ι], W.HasComparison (Plane.π A ι)) :
    GAGA := by
  apply gaga_of_polydisk
  intro k A B τ _ _ _ _ s g σ W p X π f _ hf Y _ i R ρ M
  obtain ⟨ι,_,j,_⟩ := IsProjective.embedding (f := f)
  let := Fintype.ofFinite ι
  have := p.noetherian
  have := Plane.locally_noetherian A ι
  obtain ⟨_,_,_,_,_,N,ok⟩ := h p ι
  exact N.compare_closed M _ (prod.lift_fst f j) ok

end QC
end OAI.NumberTheory.Transcendence

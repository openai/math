module

public import OAI.NumberTheory.Langlands.AG.ZariskiBase
public import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Changing base ring

A space over l can equally well be given as a space over k with
a structure map to Spec l. Here is the comparison over an l-algebra A,
characterized by a pullback square.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space

variable {k l : Type} [CommRing k] [CommRing l] (σ : k →+* l)
variable {W X Y Z : Space k}

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.baseChange
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback a b f g) :
    IsPullback (a.baseChange σ) (b.baseChange σ) (f.baseChange σ) (g.baseChange σ) :=
  isPullback_of_app (congrArg (fun t => t.baseChange σ) sq.w)
    (fun _ _ _ => sq.app_ext) (fun _ => sq.exists_app)

/-- The natural projection on underlying points. -/
def Space.ptDown : (X.baseChange σ).Pt → X.Pt :=
  Pt.lift (fun x => point (X := X) x) fun φ x p => point_map (restrictMap σ φ) x p

lemma Space.continuous_ptDown : Continuous (ptDown (X := X) σ) :=
  (pt_continuous _).mpr fun _ x => continuous_point (X := X) x

lemma OpenImm.baseChange {f : X ⟶ Y} (hf : OpenImm f) : OpenImm (f.baseChange σ) := by
  let s := ptDown σ ⁻¹' Set.range (ptMap f)
  -- prove range equality: if one prime in s, localize first

  have sub : Set.range (ptMap (f.baseChange σ)) ⊆ s := by
    rintro _ ⟨t, rfl⟩
    exact ⟨ptDown σ t, by cases t; rfl⟩
  have lift {A} (y : Y.baseChange σ A) (hy : ∀ p, point y p ∈ s) :
      ∃ x, (f.baseChange σ).app x = y := hf.exists_lift_point _ hy
  have := hf.mono
  refine ⟨(Space.mono_iff_injective _).mpr (fun _ => (Space.mono_iff_injective _).mp hf.mono _), ?_,
    fun y hy => lift y fun p => sub (hy p)⟩
  have e : Set.range (ptMap (f.baseChange σ)) = s := by
    refine Set.Subset.antisymm sub ?_
    rw [← range_ptMap_onSet s]
    rintro _ ⟨t, rfl⟩
    obtain ⟨A, ⟨y, hy⟩, p⟩ := t
    obtain ⟨x, rfl⟩ := lift y hy
    exact ⟨point x p, rfl⟩
  exact e.symm ▸ hf.isOpen.preimage (continuous_ptDown σ)

variable {A B C : CommAlgCat.{0} l} {D : CommAlgCat.{0} k}
variable {U : Space l}

lemma restrictMap_injective : Injective (restrictMap σ (A := A) (B := B)) :=
  fun _ _ h => ConcreteCategory.hom_ext _ _ (fun a => (ConcreteCategory.congr_hom h a : restrictMap σ _ a = _))

def Spec.toBaseChange (A : CommAlgCat.{0} l) :
    Spec A ⟶ (Spec (restrictAlg σ A)).baseChange σ where
  app φ := restrictMap σ φ
  naturality _ _ := rfl

/-- Two presentations of the same space over Spec A. -/
structure Rebase (f : X ⟶ Spec (restrictAlg σ A)) (g : U ⟶ Spec A) where
  map : U ⟶ X.baseChange σ
  sq : IsPullback map g (f.baseChange σ) (Spec.toBaseChange σ A)

namespace Rebase

variable {σ} {f : X ⟶ Spec (restrictAlg σ A)} {g : U ⟶ Spec A} (r : Rebase σ f g)

def app (u : U B) : X (restrictAlg σ B) := r.map.app u

lemma naturality (φ : B ⟶ C) (u : U B) :
    X.map (restrictMap σ φ) (r.app u) = r.app (U.map φ u) :=
  (r.map.naturality φ u).symm

lemma comm (u : U B) : f.app (r.app u) = restrictMap σ (g.app u) :=
  r.sq.w_app u

lemma injective : Injective (r.app (B := B)) := fun _ _ h =>
  r.sq.app_ext h (restrictMap_injective σ (by rw [← r.comm, ← r.comm, h]))

include r in
lemma zariski [Zariski X] : Zariski U :=
  .of_isPullback r.sq

lemma lift {u : U B} {v : U C} {δ : restrictAlg σ B ⟶ restrictAlg σ C}
    (e : X.map δ (r.app u) = r.app v) :
    ∃ φ, U.map φ u = v ∧ restrictMap σ φ = δ := by
  have h : f.app (r.app u) ≫ δ = f.app (r.app v) := by
    rw [← e]
    exact (f.naturality _ _).symm
  rw [r.comm, r.comm] at h
  obtain ⟨φ, _, rfl⟩ := restrictAlg_lift σ _ _ _ h
  exact ⟨φ, r.injective ((r.naturality ..).symm.trans e), rfl⟩

lemma ess (x : X D) :
    ∃ (B : _) (u : U B) (e : restrictAlg σ B ≅ D), X.map e.hom (r.app u) = x := by
  obtain ⟨B, φ, e, hφ⟩ := restrictAlg_factor σ (f.app x)
  have h : f.app (X.map e.inv x) = restrictMap σ φ :=
    (f.naturality _ _).trans (show f.app x ≫ e.inv = _ by rw [← hφ]; simp)
  obtain ⟨u, hu, _⟩ := r.sq.exists_app (X.map e.inv x) φ h
  exact ⟨B, u, e, by rw [app, hu, ← map_comp]; simp⟩

def down : U.Pt → X.Pt := ptDown σ ∘ ptMap r.map

lemma down_point (u : U B) (p) : r.down (point u p) = point (r.app u) p := rfl

lemma down_inj : Injective r.down := by
  rintro ⟨B, u, p⟩ ⟨C, v, q⟩ h
  change r.down (point u p) = r.down (point v q) at h
  change point u p = point v q
  rw [r.down_point, r.down_point] at h
  obtain ⟨D, a, b, t, rfl, rfl, e⟩ := (point_eq_iff ..).mp h
  obtain ⟨E, φ, i, rfl⟩ := restrictAlg_factor σ a
  have e : X.map (b ≫ i.inv) (r.app v) = r.app (U.map φ u) := by
    rw [map_comp, ← e, ← map_comp, Category.assoc, i.hom_inv_id,
      Category.comp_id, r.naturality]
  obtain ⟨ψ, h, e'⟩ := r.lift e
  have bb : restrictMap σ ψ ≫ i.hom = b := by rw [e']; simp
  exact (point_eq_iff ..).mpr ⟨E, φ, ψ, (primeMap i.hom t : PrimeSpectrum (restrictAlg σ E)), rfl,
    congrArg (fun z => primeMap z t) bb, h.symm⟩

lemma down_surj : Surjective r.down := by
  rintro ⟨D, x, p⟩
  change ∃ a, r.down a = point x p
  obtain ⟨B, u, i, rfl⟩ := r.ess x
  rw [point_map]
  exact ⟨_, r.down_point u _⟩

def homeo : U.Pt ≃ₜ X.Pt :=
  let e := Equiv.ofBijective _ (show Bijective r.down from ⟨r.down_inj, r.down_surj⟩)
  { e with
    continuous_toFun := (continuous_ptDown σ).comp (continuous_ptMap r.map)
    continuous_invFun := by
      apply (pt_continuous _).mpr
      intro D x
      obtain ⟨B, u, i, rfl⟩ := r.ess x
      have : e.symm ∘ point (X.map i.hom (r.app u)) =
          point u ∘ (primeMap i.hom : _ → PrimeSpectrum (restrictAlg σ B)) := by
        funext p
        exact (e.symm_apply_eq ..).mpr (point_map _ _ _)
      change Continuous (e.symm ∘ _)
      rw [this]
      exact (continuous_point u).comp (continuous_primeMap i.hom) }

lemma span (u : U B) :
    r.homeo ⁻¹' Set.range (point (r.app u)) = Set.range (point u) :=
  Set.ext fun t => exists_congr fun p =>
    r.homeo.injective.eq_iff (a := point u p) (b := t)


set_option backward.isDefEq.respectTransparency.types false in
lemma chart (u : U B) : IsChart u ↔ IsChart (r.app u) := by
  have s : r.homeo ⁻¹' Set.range (ptMap (ofPoint (r.app u))) =
      Set.range (ptMap (ofPoint u)) := by
    rw [range_ptMap_ofPoint, range_ptMap_ofPoint, r.span]
  constructor
  · intro h
    constructor
    · rw [Space.mono_iff_injective]
      intro D φ ψ e
      obtain ⟨E, a, i, rfl⟩ := restrictAlg_factor σ φ
      change X.map _ _ = X.map ψ _ at e
      have e' : X.map (ψ ≫ i.inv) (r.app u) = r.app (U.map a u) := by
        rw [map_comp, ← e, ← map_comp, Category.assoc, i.hom_inv_id, Category.comp_id, r.naturality]
      obtain ⟨b, hb, eb⟩ := r.lift e'
      have : b = a := (Space.mono_iff_injective _).mp h.mono _ hb
      rw [← this, eb]; simp
    · rw [← r.homeo.isOpen_preimage, s]
      exact h.isOpen
    · intro D x hx
      obtain ⟨E, v, i, rfl⟩ := r.ess x
      obtain ⟨φ, e⟩ := h.exists_lift_point v (by
        rw [← s]
        intro p
        have := hx (primeMap i.inv p)
        rw [point_map, ← primeMap_comp, i.hom_inv_id, primeMap_id] at this
        exact this)
      change U.map φ u = v at e
      exact ⟨restrictMap σ φ ≫ i.hom, by rw [ofPoint_app, map_comp, r.naturality, e]⟩
  · intro h
    constructor
    · rw [Space.mono_iff_injective]
      intro C φ ψ e
      apply restrictMap_injective σ
      apply (Space.mono_iff_injective _).mp h.mono
      change U.map φ u = U.map ψ u at e
      rw [ofPoint_app, ofPoint_app, r.naturality, r.naturality, e]
    · rw [← s]
      exact h.isOpen.preimage r.homeo.continuous
    · intro C v hv
      rw [← s] at hv
      obtain ⟨δ, e⟩ := h.exists_lift_point (r.app v) hv
      obtain ⟨φ, hφ, _⟩ := r.lift e
      exact ⟨φ, hφ⟩

lemma universal (u : U B) : IsIso (ofPoint u) ↔ IsIso (ofPoint (r.app u)) := by
  have s : r.homeo ⁻¹' Set.range (ptMap (ofPoint (r.app u))) =
      Set.range (ptMap (ofPoint u)) := by
    rw [range_ptMap_ofPoint, range_ptMap_ofPoint, r.span]
  have aux {k : Type} [CommRing k] {X Y : Space k} (f : X ⟶ Y) :
      IsIso f ↔ OpenImm f ∧ Set.range (ptMap f) = Set.univ :=
    ⟨fun _ => ⟨.of_isIso _, Set.range_eq_univ.mpr (ptHomeo (asIso f)).surjective⟩,
      fun h => h.1.isIso (Set.range_eq_univ.mp h.2)⟩
  rw [aux, aux, ← s]
  exact and_congr (r.chart u) ((Set.preimage_injective.mpr r.homeo.surjective).eq_iff (b := Set.univ))


private lemma specIso (i : D ≅ restrictAlg σ B) : IsIso (Spec.map i.hom) :=
  ⟨Spec.map i.inv, by rw [← Spec.map_comp, i.inv_hom_id, Spec.map_id],
    by rw [← Spec.map_comp, i.hom_inv_id, Spec.map_id]⟩

include r

lemma affine (h : IsAffine X) : IsAffine U := by
  obtain ⟨D, ⟨e⟩⟩ := h
  obtain ⟨B, u, i, hi⟩ := r.ess (e.hom.app (𝟙 _))
  have e' : r.app u = X.map i.inv (e.hom.app (𝟙 _)) := by rw [← hi, ← map_comp]; simp
  have : IsIso (ofPoint u) := by
    rw [r.universal, e', ofPoint_map, ofPoint_app_id]
    have : IsIso (Spec.map i.inv) := specIso i.symm
    infer_instance
  exact ⟨_, ⟨asIso (ofPoint u)⟩⟩

lemma scheme [IsScheme X] : IsScheme U where
  toZariski := r.zariski
  small := small_of_injective r.homeo.injective
  exists_chart t := by
    obtain ⟨D, x, hx, p, hp⟩ := IsScheme.exists_chart (r.down t)
    obtain ⟨B, u, i, rfl⟩ := r.ess x
    refine ⟨B, u, (r.chart u).mpr ?_, ?_⟩
    · have : IsIso (Spec.map i.inv) := specIso i.symm
      have h := (OpenImm.of_isIso (Spec.map i.inv)).comp hx
      rwa [ofPoint_map, ← Category.assoc, ← Spec.map_comp, i.hom_inv_id,
        Spec.map_id, Category.id_comp] at h
    · rw [← r.span]
      rw [point_map] at hp
      exact ⟨_, hp⟩

lemma closed (hf : IsClosedMap (ptMap f)) : IsClosedMap (ptMap g) := by
  let D := restrictAlg σ A
  let e : PrimeSpectrum D ≃ₜ PrimeSpectrum A := .refl _
  have h : ptMap g =
      (ptSpec A).symm ∘ e ∘ ptSpec D ∘ ptMap f ∘ r.homeo := by
    funext t
    apply (ptSpec A).injective
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    cases t with | point _ u p =>
      change primeMap (g.app u) p = e (primeMap (f.app (r.app u)) p)
      rw [r.comm]
      rfl
  rw [h]
  exact (ptSpec A).symm.isClosedMap.comp
    (e.isClosedMap.comp ((ptSpec D).isClosedMap.comp (hf.comp r.homeo.isClosedMap)))

end Rebase
end OAI.NumberTheory.Langlands.AG

module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Rational expressions for sampled projective coordinates

* Lifting into closed subschemes can be tested jointly.
* Local polynomial tuple at a chosen point.
-/

public section
noncomputable section

open CategoryTheory Limits
namespace AlgebraicGeometry

/-- Lifting into a closed subscheme can be tested after applying a
jointly injective family of ring homomorphisms. -/
theorem Scheme.Hom.exists_pt_of_jointly {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsClosedImmersion f] {R : Type} [CommRing R]
    {I : Sort*} {S : I → Type} [∀ i, CommRing (S i)]
    (φ : ∀ i, R →+* S i) (hφ : ∀ a b, (∀ i, φ i a = φ i b) → a = b)
    (y : Y.pt R) (h : ∀ i, ∃ x, f.pt x = y.map (φ i)) :
    ∃ x, f.pt x = y := by
  have : IsIso (pullback.fst y.hom f) := by
    apply IsClosedImmersion.isIso_of_injective_of_isAffine
    intro a b e
    apply Sp.global.symm.injective
    apply hφ
    intro i
    obtain ⟨x, hx⟩ := h i
    have hw : Sp.map (φ i) ≫ y.hom = x.hom ≫ f := congrArg pt.hom hx.symm
    have he (c) : φ i (Sp.global.symm c) = Sp.global.symm ((Sp.map (φ i)).appTop c) :=
      (ConcreteCategory.congr_hom (ΓSpecIso_naturality (CommRingCat.ofHom (φ i))) c).symm
    rw [he, he, ← pullback.lift_fst _ _ hw, comp_appTop, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, e]
  refine ⟨⟨inv (pullback.fst y.hom f) ≫ pullback.snd _ _⟩, pt.ext ?_⟩
  change (_ ≫ _) ≫ f = _
  rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
namespace PSpace

variable {ι : Type} {R K : Type} [CommRing R] [Field K]

/-- Around a chosen specialization to a field, we may select
(projective) coordinates in R. On field points the tuple will always
represent the desired point unless it becomes zero. -/
lemma exists_weak_coord [Finite ι] (x : (PSpace ι).pt R)
    (φ : R →+* K) {b : ι} (hb : InChart (x.map φ) b) :
    ∃ v : ι → R, φ (v b) ≠ 0 ∧
      ∀ {L : Type} [Field L] (ψ : R →+* L),
        ψ ∘ v = 0 ∨ Rep (x.map ψ) (ψ ∘ v) := by
  have hx : (Sp.pt φ).support ∈ x.hom ⁻¹ᵁ chart b := by
    exact inChart_iff.mp hb
  obtain ⟨_, ⟨r, rfl⟩, hr, h⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open hx
      (x.hom ⁻¹ᵁ chart b).isOpen
  have hφ : φ r ≠ 0 := fun e => hr (show φ r ∈ IsLocalRing.maximalIdeal K from e ▸ zero_mem _)
  let a := algebraMap R (Localization.Away r)
  have hi : InChart (x.map a) b := by
    rintro p -
    apply h
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).subset ⟨p, rfl⟩
  obtain ⟨⟨_, n, rfl⟩, he⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers r) (normVec b (x.map a))
  choose v hv using he
  let w := fun i => r * v i
  have hu : IsUnit (a r * a (r ^ n)) := by
    rw [map_pow]
    have h₁ : IsUnit (a r) := IsLocalization.Away.algebraMap_isUnit _
    exact h₁.mul (h₁.pow _)
  have heq : a ∘ w = hu.unit • normVec b (x.map a) := by
    funext i
    change a (_ * _) = (a r * a (r ^ n)) * _
    rw [map_mul, hv, Algebra.smul_def, ← mul_assoc]
  have main {L : Type} [Field L] (ψ : R →+* L) (hψ : ψ r ≠ 0) :
      Rep (x.map ψ) (ψ ∘ w) := by
    have e : (IsLocalization.Away.lift _ hψ.isUnit).comp a = ψ :=
      RingHom.ext (IsLocalization.Away.lift_eq _ hψ.isUnit)
    rw [← e, ← Scheme.pt.map_map]
    exact Rep.map (v := a ∘ w) (heq.symm ▸ hi.rep.unit_smul hu.unit) _
  refine ⟨w, ((main φ hφ).inChart_iff.mp hb).ne_zero, fun {L} _ ψ => ?_⟩
  by_cases hψ : ψ r = 0
  · left
    funext i
    simp [w, hψ]
  · exact Or.inr (main ψ hψ)

end PSpace
end AlgebraicGeometry

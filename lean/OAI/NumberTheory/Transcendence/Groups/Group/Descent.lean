module

public import OAI.NumberTheory.Transcendence.Groups.Group.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import OAI.NumberTheory.Transcendence.Shared.Smooth
import Mathlib.RingTheory.Smooth.Flat
public import OAI.NumberTheory.Transcendence.Groups.Affine.Units
import OAI.NumberTheory.Transcendence.Groups.Affine.Null
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Smoothness and descent for algebraic groups

* Generic smoothness for dominant maps.
* Smoothness of surjective homomorphisms.
* Descent of regular functions constant on fibers.

The last uses faithfully flat descent and reducedness of the tensor square,
a consequence of smooth base change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Function

variable {X Y : Type} [Preaffine X] [Preaffine Y]

attribute [local instance] RingHom.ker_isPrime

section

variable [Affine X] [ZFiniteType Y]

private theorem coord_jacobson : IsJacobsonRing (coords X) :=
  isJacobsonRing_of_finiteType (A := ℂ)

/-- For a dominant map there is a nonempty open subset of the source
where the map is smooth (assuming the target nonempty). -/
theorem Regular.exists_zOpen_isSmoothAt [Nonempty Y] {f : X → Y} (hf : Regular f)
    (hd : zClosure (range f) = univ) :
    letI := hf.pullAlgebra
    ∃ s : Set X, ZOpen s ∧ s.Nonempty ∧ ∀ x ∈ s, Algebra.IsSmoothAt (coords Y) (RingHom.ker (point x)) := by
  let := hf.pullAlgebra
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  have h := nonempty_smoothLocus (R := coords Y) (S := coords X) (hf.injective_pull_iff.mpr hd)
  have ho : IsOpen (Algebra.smoothLocus (coords Y) (coords X)) := Algebra.isOpen_smoothLocus
  let := zariski X
  refine ⟨_, ho.preimage continuous_toSpec, ?_, fun x hx => hx⟩
  obtain ⟨p, hp, hm⟩ := nonempty_inter_closedPoints h ho.isLocallyClosed
  obtain ⟨x, hx⟩ := isMaximal_iff_ker_point.mp (p.isClosed_singleton_iff_isMaximal.mp hm)
  replace hx : toSpec x = p := PrimeSpectrum.ext hx
  exact ⟨x, show toSpec x ∈ _ from hx.symm ▸ hp⟩

end

section

variable [Group X] [Group Y] [RegularMul X] [RegularMul Y]

/-- Pullback along left multiplication. -/
def leftTranslation (a : X) : coords X ≃ₐ[ℂ] coords X :=
  AlgEquiv.ofAlgHom
    ((regular_const (y := a)).mul regular_id').pull
    ((regular_const (y := a⁻¹)).mul regular_id').pull
    (by
      apply AlgHom.ext; intro g
      exact Subtype.ext (funext fun x => congrArg g.val (inv_mul_cancel_left _ _)))
    (by
      apply AlgHom.ext; intro g
      exact Subtype.ext (funext fun x => congrArg g.val (mul_inv_cancel_left _ _)))

@[simp] theorem leftTranslation_apply (a : X) (g : coords X) (x : X) :
    (leftTranslation a g).val x = g.val (a * x) := rfl

theorem exists_leftTranslation_ideal [Affine X] {p q : Ideal (coords X)}
    (hp : p.IsMaximal) (hq : q.IsMaximal) :
    ∃ a, p = q.comap (leftTranslation a).toRingEquiv := by
  obtain ⟨x, rfl⟩ := isMaximal_iff_ker_point.mp hp
  obtain ⟨y, rfl⟩ := isMaximal_iff_ker_point.mp hq
  refine ⟨x * y⁻¹, Ideal.ext fun g => ?_⟩
  change g.val x = 0 ↔ g.val (x * y⁻¹ * y) = 0
  simp

variable [Affine X]

variable (X) in
theorem smooth_group : Algebra.Smooth ℂ (coords X) := by
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation ℂ (coords X) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  apply smooth_of_homogeneous (algebraMap ℂ (coords X)).injective
  intro p q hp hq
  obtain ⟨a, ha⟩ := exists_leftTranslation_ideal hp hq
  exact ⟨RingEquiv.refl _, (leftTranslation a).toRingEquiv, (leftTranslation a).commutes, ha⟩

theorem Regular.smooth_of_dense [ZFiniteType Y] {f : X →* Y} (hf : Regular f)
    (hd : zClosure (range f) = univ) : hf.pull.toRingHom.Smooth := by
  let := hf.pullAlgebra
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  apply smooth_of_homogeneous (R := coords Y) (S := coords X) (hf.injective_pull_iff.mpr hd)
  intro p q hp hq
  obtain ⟨a, ha⟩ := exists_leftTranslation_ideal hp hq
  refine ⟨(leftTranslation (f a)).toRingEquiv, (leftTranslation a).toRingEquiv, fun g => ?_, ha⟩
  exact Subtype.ext (funext fun x => congrArg g.val (map_mul f a x))

theorem Regular.smooth_of_surjective [ZFiniteType Y] {f : X →* Y} (hf : Regular f)
    (hs : Surjective f) : hf.pull.toRingHom.Smooth :=
  hf.smooth_of_dense (by simp [range_eq_univ.mpr hs])

end

section

variable [Affine Y]

theorem Regular.faithfullyFlat_of_flat {f : X → Y} (hf : Regular f)
    (hs : Surjective f) (h : hf.pull.toRingHom.Flat) :
    hf.pull.toRingHom.FaithfullyFlat := by
  let := hf.pullAlgebra
  have : Module.Flat (coords Y) (coords X) := h
  change Module.FaithfullyFlat (coords Y) (coords X)
  constructor
  intro p hp
  obtain ⟨y, rfl⟩ := isMaximal_iff_ker_point.mp hp
  obtain ⟨x, rfl⟩ := hs y
  rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]
  exact ne_top_of_le_ne_top (isMaximal_ker_point x).ne_top
    (Ideal.map_le_iff_le_comap.mpr (fun _ hz => hz))

variable [Affine X]

theorem Regular.faithfullyFlat_iff {f : X → Y} (hf : Regular f) :
    hf.pull.toRingHom.FaithfullyFlat ↔ Surjective f ∧ hf.pull.toRingHom.Flat := by
  refine ⟨fun h => ⟨?_, h.flat⟩, fun ⟨hs, h⟩ => hf.faithfullyFlat_of_flat hs h⟩
  rw [← range_eq_univ, hf.range_eq_preimage_toSpec,
    range_eq_univ.mpr (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp h).2, preimage_univ]

open scoped TensorProduct in
private theorem descent_aux (R S : Type) [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
    [Algebra.FiniteType ℂ S] [IsReduced S] [Algebra.Smooth R S] [Module.FaithfullyFlat R S]
    (b : S)
    (h : ∀ u v : S →ₐ[ℂ] ℂ, (∀ a : R, u (algebraMap R S a) = v (algebraMap R S a)) → u b = v b) :
    b ∈ range (algebraMap R S) := by
  have : Algebra.FiniteType ℂ (S ⊗[R] S) := .trans (S := S) inferInstance inferInstance
  have := isReduced_of_smooth S (S ⊗[R] S)
  let i : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
  let j : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  apply (Algebra.IsEffective.of_faithfullyFlat R S b).mp
  apply eq_zero_of_forall_algHom ℂ ℂ
  intro φ
  change φ (i b - j b) = _
  rw [map_sub, sub_eq_zero]
  exact h (φ.comp (i.restrictScalars ℂ)) (φ.comp (j.restrictScalars ℂ)) fun a =>
    congrArg φ ((i.commutes a).trans (j.commutes a).symm)

theorem Regular.range_pull_of_smooth {f : X → Y} (hf : Regular f) (hs : Surjective f)
    (h : hf.pull.toRingHom.Smooth) (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x x', f x = f x' → b.val x = b.val x' := by
  constructor
  · rintro ⟨a, rfl⟩ x x' hx
    exact congrArg a.val hx
  intro hb
  let := hf.pullAlgebra
  have := hf.pullAlgebra_tower
  have : Algebra.Smooth (coords Y) (coords X) := h
  have : Module.FaithfullyFlat (coords Y) (coords X) := hf.faithfullyFlat_of_flat hs h.flat
  apply descent_aux (coords Y) (coords X) b
  intro u v he
  obtain ⟨x, rfl⟩ := point_surjective u
  obtain ⟨x', rfl⟩ := point_surjective v
  exact hb x x' (point_injective (AlgHom.ext he))

theorem Regular.of_comp_smooth {Z : Type} [Preaffine Z] {f : X → Y} {g : Y → Z}
    (hf : Regular f) (hs : Surjective f) (h : hf.pull.toRingHom.Smooth)
    (hg : Regular (g ∘ f)) : Regular g := by
  intro b hb
  obtain ⟨a, ha⟩ := (hf.range_pull_of_smooth hs h ⟨_, hg hb⟩).mpr
    (fun _ _ hx => congrArg (b ∘ g) hx)
  have he : a.val = b ∘ g := hs.injective_comp_right (congrArg Subtype.val ha)
  rw [← he]
  exact a.prop

end

section

variable [Group X] [Group Y] [RegularMul X] [RegularMul Y] [Affine X] [Affine Y]

theorem Regular.faithfullyFlat_of_surjective {f : X →* Y} (hf : Regular f)
    (hs : Surjective f) : hf.pull.toRingHom.FaithfullyFlat :=
  hf.faithfullyFlat_of_flat hs (hf.smooth_of_surjective hs).flat

/-- A function whose pullback along a surjective morphism of affine groups
is regular is itself regular. -/
theorem Regular.of_comp_surjective {Z : Type} [Preaffine Z] {f : Y → Z}
    (q : X →* Y) (hq : Regular q) (hs : Surjective q) (hf : Regular (f ∘ q)) :
    Regular f :=
  hq.of_comp_smooth hs (hq.smooth_of_surjective hs) hf

theorem Regular.symm_mulEquiv {f : X ≃* Y} (hf : Regular f) : Regular f.symm :=
  Regular.of_comp_surjective f.toMonoidHom hf f.surjective
    (regular_id.congr fun x => (f.symm_apply_apply x).symm)

theorem Regular.range_pull_iff_of_surjective {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x : X, ∀ k ∈ f.ker, b.val (x * k) = b.val x := by
  rw [hf.range_pull_of_smooth hs (hf.smooth_of_surjective hs)]
  refine ⟨fun h x k (hk : f k = 1) => h _ _ (by rw [map_mul, hk, mul_one]), ?_⟩
  intro h x x' he
  simpa using h x' (x'⁻¹ * x) (show f _ = 1 by simp [he])

variable {Z : Type} [Preaffine Z] [Group Z]

theorem Regular.liftOfSurjective {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    {g : X →* Z} (hg : Regular g) (h : f.ker ≤ g.ker) :
    Regular (f.liftOfSurjective hs ⟨g, h⟩) :=
  Regular.of_comp_surjective f hf hs (hg.congr fun x =>
    (f.liftOfRightInverse_comp_apply _ (rightInverse_surjInv hs) ⟨g, h⟩ x).symm)

theorem Regular.exists_factor {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    {g : X →* Z} (hg : Regular g) (h : f.ker ≤ g.ker) :
    ∃ k : Y →* Z, Regular k ∧ k.comp f = g :=
  ⟨_, hf.liftOfSurjective hs hg h, f.liftOfRightInverse_comp _ (rightInverse_surjInv hs) ⟨g, h⟩⟩

variable [RegularInv Y]

/-- The image of pullback consists of functions invariant under the kernel. -/
theorem Regular.range_pull_iff {f : X →* Y} (hf : Regular f) (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x : X, ∀ k ∈ f.ker, b.val (x * k) = b.val x := by
  constructor
  · rintro ⟨a, rfl⟩ x k (hk : f k = 1)
    exact congrArg a.val (show f (x * k) = f x by rw [map_mul, hk, mul_one])
  intro h
  have := hf.zClosed_monoidHom_range.affine_subgroup
  obtain ⟨a, rfl⟩ := (hf.monoidHom_rangeRestrict.range_pull_iff_of_surjective
    f.rangeRestrict_surjective b).mpr fun x k hk => h x k (congrArg Subtype.val hk)
  obtain ⟨a, rfl⟩ := zInducing_subtype_val.surjective_pull a
  exact ⟨a, rfl⟩

theorem Regular.zInducing_of_injective {f : X →* Y} (hf : Regular f) (hi : Injective f) :
    ZInducing f := by
  refine hf.zInducing_iff.mpr fun b => (hf.range_pull_iff b).mpr ?_
  intro x k hk
  rw [show k = 1 from hi ((show f k = 1 from hk).trans (map_one f).symm), mul_one]

end

end OAI.NumberTheory.Transcendence.Groups

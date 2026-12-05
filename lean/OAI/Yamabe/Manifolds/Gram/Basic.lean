module

public import OAI.Yamabe.Manifolds.Gram.Forms
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

namespace OAI

/-! Basic operations on `Gram`, inverse (sharp), length and adjoint. -/

@[expose] public section

noncomputable section
namespace Yamabe.Manifolds

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] lemma Gram.std_apply (x y : E) : std E x y = inner ℝ x y := rfl
@[simp] lemma Gram.length_std (x : E) : (std E).length x = ‖x‖ := by
  rw [length, std_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]

lemma IsGram.std (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsGram (Gram.std E) :=
  ⟨fun x y ↦ real_inner_comm y x, fun {_} ↦ real_inner_self_pos.mpr⟩
end

open ContinuousLinearMap
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {g : Gram E} {h : Gram F}

namespace Gram

@[simp] lemma pull_apply (A : E →L[ℝ] F) (h : Gram F) (x y : E) :
    h.pull A x y = h (A x) (A y) := rfl

lemma pull_id (g : Gram E) : g.pull (.id ℝ E) = g := by
  ext; rfl

lemma pull_pull (k : Gram H) (B : F →L[ℝ] H) (A : E →L[ℝ] F) :
    (k.pull B).pull A = k.pull (B ∘L A) := by ext; rfl

@[simp] lemma cross_apply (g : Gram E) (h : Gram F) (x y : E × F) :
    g.cross h x y = g x.1 y.1 + h x.2 y.2 := rfl

@[simp] lemma length_zero (g : Gram E) : g.length 0 = 0 := by simp [length]
@[simp] lemma length_neg (g : Gram E) (x : E) : g.length (-x) = g.length x := by simp [length]

lemma length_nonneg (g : Gram E) (x : E) : 0 ≤ g.length x :=
  Real.sqrt_nonneg _

lemma length_smul (g : Gram E) (a : ℝ) (x : E) :
    g.length (a • x) = |a| * g.length x := by
  rw [length, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]; rfl

lemma adj_def (g : Gram E) (h : Gram F) (A : E →L[ℝ] F) (y : F) :
    g.adj h A y = g.inverse ((h y) ∘L A) := by
  unfold adj; rfl

lemma isInvertible_of_injective [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) {A : E →L[ℝ] F}
    (hi : Function.Injective A) : A.IsInvertible := by
  have hs : Function.Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

end Gram

namespace IsGram
variable (hg : IsGram g)
include hg

lemma nonneg (x : E) : 0 ≤ g x x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (hg.pos hx).le

lemma self_eq_zero {x : E} : g x x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (hg.pos hx).ne' h, fun h ↦ by simp [h]⟩

lemma injective : Function.Injective g :=
  (injective_iff_map_eq_zero g).mpr fun x hx ↦
    hg.self_eq_zero.mp (by rw [hx]; rfl)

lemma ext_left {x y : E} (he : ∀ z, g x z = g y z) : x = y :=
  hg.injective (ext he)

lemma ext_right {x y : E} (he : ∀ z, g z x = g z y) : x = y :=
  hg.ext_left fun z ↦ by rw [hg.symm, he, hg.symm]

lemma length_eq_zero {x : E} : g.length x = 0 ↔ x = 0 :=
  (Real.sqrt_eq_zero (hg.nonneg _)).trans hg.self_eq_zero

lemma length_pos {x : E} (hx : x ≠ 0) : 0 < g.length x :=
  Real.sqrt_pos.mpr (hg.pos hx)

lemma length_sq (x : E) : g.length x ^ 2 = g x x :=
  Real.sq_sqrt (hg.nonneg x)

/-- To transport inner-product-space lemmas; beware of the second norm
instance, use abstract lemmas or a type synonym. -/
@[implicit_reducible] def core : InnerProductSpace.Core ℝ E where
  inner x y := g x y
  conj_inner_symm x y := hg.symm y x
  re_inner_nonneg := hg.nonneg
  add_left := by intros; rw [map_add]; rfl
  smul_left := by intros; rw [map_smul]; rfl
  definite _ := hg.self_eq_zero.mp

lemma length_add_le (x y : E) : g.length (x + y) ≤ g.length x + g.length y :=
  letI : Norm E := ⟨g.length⟩
  hg.core.toNormedSpaceCore.norm_triangle x y

lemma abs_le (x y : E) : |g x y| ≤ g.length x * g.length y :=
  letI := hg.core
  InnerProductSpace.Core.norm_inner_le_norm (𝕜 := ℝ) x y

lemma sq_le (x y : E) : (g x y) ^ 2 ≤ g x x * g y y := by
  simpa only [sq_abs, mul_pow, hg.length_sq] using
    pow_le_pow_left₀ (abs_nonneg _) (hg.abs_le x y) 2

lemma pull {A : F →L[ℝ] E} (hi : Function.Injective A) : IsGram (g.pull A) :=
  ⟨fun x y ↦ hg.symm _ _, fun {x} hx ↦ hg.pos (by simpa using hi.ne hx)⟩

lemma cross (hh : IsGram h) : IsGram (g.cross h) := by
  constructor
  · intro x y
    rw [Gram.cross_apply, Gram.cross_apply, hg.symm, hh.symm]
  · rintro ⟨x, y⟩ hp
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy ↦ hp (Prod.ext hx hy)
      exact add_pos_of_nonneg_of_pos (hg.nonneg _) (hh.pos hy)
    · exact add_pos_of_pos_of_nonneg (hg.pos hx) (hh.nonneg _)

lemma add {g' : Gram E} (hg' : IsGram g') : IsGram (g + g') :=
  ⟨fun _ _ ↦ congrArg₂ (· + ·) (hg.symm _ _) (hg'.symm _ _),
    fun {_} hx ↦ add_pos (hg.pos hx) (hg'.pos hx)⟩

lemma smul {a : ℝ} (ha : 0 < a) : IsGram (a • g) :=
  ⟨fun _ _ ↦ congrArg (a * ·) (hg.symm _ _),
    fun {_} hx ↦ mul_pos ha (hg.pos hx)⟩

set_option maxSynthPendingDepth 6 in
lemma mix {g' : Gram E} (hg' : IsGram g') {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsGram ((1 - t) • g + t • g') := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, sub_zero, one_smul, zero_smul, add_zero]; exact hg
  rcases ht.2.eq_or_lt with k | k
  · rw [k, sub_self, zero_smul, one_smul, zero_add]; exact hg'
  exact (hg.smul (sub_pos.mpr k)).add (hg'.smul h)

omit hg in
lemma convex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Convex ℝ {g : Gram E | IsGram g} := by
  intro g hg h hh a b ha hb hab
  have hm : a = 1 - b := eq_sub_of_add_eq hab
  subst a
  exact mix hg hh ⟨hb, sub_nonneg.mp ha⟩

variable [FiniteDimensional ℝ E]

lemma isInvertible : g.IsInvertible := by
  refine Gram.isInvertible_of_injective ?_ hg.injective
  rw [← LinearMap.toContinuousLinearMap.finrank_eq]
  exact (Module.finrank_linearMap_self ℝ ℝ E).symm

lemma apply_inverse (l : E →L[ℝ] ℝ) : g (g.inverse l) = l :=
  hg.isInvertible.self_apply_inverse l

lemma inverse_apply (x : E) : g.inverse (g x) = x :=
  hg.isInvertible.inverse_apply_self x

lemma apply_adj (h : Gram F) (A : E →L[ℝ] F) (y : F) (x : E) :
    g (g.adj h A y) x = h y (A x) := by
  rw [Gram.adj_def, hg.apply_inverse]; rfl

lemma apply_adj_right (hh : IsGram h) (A : E →L[ℝ] F) (x : E) (y : F) :
    g x (g.adj h A y) = h (A x) y := by
  rw [hg.symm, hg.apply_adj, hh.symm]

lemma adj_comp [FiniteDimensional ℝ F] (hh : IsGram h) (k : Gram H)
    (B : F →L[ℝ] H) (A : E →L[ℝ] F) :
    g.adj k (B ∘L A) = (g.adj h A) ∘L h.adj k B := by
  ext z
  apply hg.ext_left
  intro x
  simp only [comp_apply, hg.apply_adj, hh.apply_adj]

lemma adj_adj [FiniteDimensional ℝ F] (hh : IsGram h) (A : E →L[ℝ] F) :
    h.adj g (g.adj h A) = A := by
  ext x
  apply hh.ext_left
  intro y
  rw [hh.apply_adj, hg.apply_adj_right hh]

end IsGram

namespace IsGramIso

lemma refl (g : Gram E) : IsGramIso g g (.id ℝ E) :=
  ⟨⟨.refl ℝ E, rfl⟩, fun _ _ ↦ rfl⟩

lemma of_pull (h : Gram F) {A : E →L[ℝ] F} (hi : A.IsInvertible) :
    IsGramIso (h.pull A) h A :=
  ⟨hi, fun _ _ ↦ rfl⟩

lemma comp {k : Gram H} {B : F →L[ℝ] H} {A : E →L[ℝ] F}
    (hb : IsGramIso h k B) (ha : IsGramIso g h A) :
    IsGramIso g k (B ∘L A) :=
  ⟨hb.isInvertible.comp ha.isInvertible, fun _ _ ↦ (hb.map _ _).trans (ha.map _ _)⟩

variable {A : E →L[ℝ] F} (ha : IsGramIso g h A)
include ha

lemma injective : Function.Injective A := ha.isInvertible.injective
lemma surjective : Function.Surjective A := ha.isInvertible.surjective
lemma self_apply_inverse (y : F) : A (A.inverse y) = y := ha.isInvertible.self_apply_inverse y
lemma inverse_apply_self (x : E) : A.inverse (A x) = x := ha.isInvertible.inverse_apply_self x

lemma pull_eq : h.pull A = g := by ext; exact ha.map _ _

lemma map_left (x : E) (y : F) : h (A x) y = g x (A.inverse y) := by
  rw [← ha.map, ha.self_apply_inverse]

lemma map_right (y : F) (x : E) : h y (A x) = g (A.inverse y) x := by
  rw [← ha.map, ha.self_apply_inverse]

lemma inverse : IsGramIso h g A.inverse :=
  ⟨ha.isInvertible.inverse, fun _ _ ↦ by
    rw [← ha.map, ha.self_apply_inverse, ha.self_apply_inverse]⟩

lemma isGram_of_target (hh : IsGram h) : IsGram g :=
  ha.pull_eq ▸ hh.pull ha.injective

lemma isGram_iff : IsGram g ↔ IsGram h :=
  ⟨ha.inverse.isGram_of_target, ha.isGram_of_target⟩

lemma length_map (x : E) : h.length (A x) = g.length x := congrArg _ (ha.map x x)

lemma adj_eq_inverse [FiniteDimensional ℝ E] (hg : IsGram g) :
    g.adj h A = A.inverse := by
  ext y
  exact hg.ext_left fun x ↦ by rw [hg.apply_adj, ha.map_right]

lemma adj_natural [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (hg : IsGram g)
    {g' : Gram H} {h' : Gram K}
    {B : H →L[ℝ] K} (hb : IsGramIso g' h' B)
    {C : E →L[ℝ] H} {D : F →L[ℝ] K} (he : ∀ x, D (A x) = B (C x)) (y : H) :
    h.adj h' D (B y) = A (g.adj g' C y) := by
  have hh := ha.isGram_iff.mp hg
  apply hh.ext_left
  intro z
  obtain ⟨x, rfl⟩ := ha.surjective z
  rw [hh.apply_adj, he, hb.map, ha.map, hg.apply_adj]

lemma sharp_natural [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hg : IsGram g)
    {l : E →L[ℝ] ℝ} {m : F →L[ℝ] ℝ} (he : ∀ x, m (A x) = l x) :
    h.inverse m = A (g.inverse l) := by
  have hh := ha.isGram_iff.mp hg
  apply hh.ext_left
  intro z
  obtain ⟨x, rfl⟩ := ha.surjective z
  rw [hh.apply_inverse, he, ha.map, hg.apply_inverse]

end IsGramIso

lemma IsGramIso.of_inner {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    IsGramIso (Gram.std E) (Gram.std F) e.toContinuousLinearEquiv.toContinuousLinearMap :=
  ⟨isInvertible_equiv, fun x y ↦ e.inner_map_map x y⟩

end Yamabe.Manifolds

end

end

end OAI

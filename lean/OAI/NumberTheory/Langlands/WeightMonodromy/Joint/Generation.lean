module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Lift
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.IsContinuous.ContinuousTensor
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import OAI.MeasureTheory.Langlands.HaarProb

/-!
# Compact generation by Stone-Weierstrass
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open MeasureTheory.Langlands

open _root_.MeasureTheory
open scoped TensorProduct InnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K]

variable (p : FRep ℂ K → Prop)

def Coeff (f : C(K, ℂ)) : Prop :=
  ∃ X : FRep ℂ K, p X ∧ X.IsContinuous ∧ ∃ (v : X) (l : X →ₗ[ℂ] ℂ),
    ∀ g, f g = l (X.ρ g v)

lemma coeff_mul (ht : ∀ X Y, p X → p Y → p (X.tensor Y)) (a b) :
    Coeff p a → Coeff p b → Coeff p (a * b) := by
  rintro ⟨X, hX, h, v, l, hv⟩ ⟨Y, hY, h', w, m, hw⟩
  refine ⟨X.tensor Y, ht _ _ hX hY, h.tensor h', v ⊗ₜ w,
    TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ l m), fun g => ?_⟩
  rw [ContinuousMap.mul_apply, hv, hw, FRep.ρ_tensor, TensorProduct.map_tmul,
    TensorProduct.lift.tmul]
  rfl

variable [IsTopologicalGroup K] [CompactSpace K]

lemma coeff_star (hd : ∀ X, p X → p X.dual) (a) : Coeff p a → Coeff p (star a) := by
  rintro ⟨X, hX, h, v, l, hv⟩
  obtain ⟨U, ⟨e⟩⟩ := h.unitary
  let i : X ≃ₗ[ℂ] U.Space := e.toLinearEquiv
  have hi g x : i (X.ρ g x) = U.act g (i x) := e.isIntertwining _ _ g x
  obtain ⟨w, hw⟩ := (InnerProductSpace.toDual ℂ U.Space).surjective
    (l ∘ₗ i.symm.toLinearMap).toContinuousLinearMap
  have hl x : l x = ⟪w, i x⟫_ℂ := by
    change _ = (InnerProductSpace.toDual ℂ _ w) (i x)
    rw [hw]
    exact congrArg l (i.symm_apply_apply x).symm
  refine ⟨X.dual, hd _ hX, h.dual, (innerSL ℂ (i v)).toLinearMap ∘ₗ i.toLinearMap,
    Module.Dual.eval ℂ _ (i.symm w), fun g => ?_⟩
  change (starRingEnd ℂ) (a g) = ⟪i v, i (X.ρ g⁻¹ (i.symm w))⟫_ℂ
  rw [hv, hl, inner_conj_symm, hi, hi, LinearEquiv.apply_symm_apply, U.inner_act]

def span := Submodule.span ℂ {f | Coeff p f}

omit [IsTopologicalGroup K] [CompactSpace K] in
lemma sub {f} (h : Coeff p f) : f ∈ span p := Submodule.subset_span h

def alg (h1 : p 1) (ht : ∀ X Y, p X → p Y → p (X.tensor Y)) (hd : ∀ X, p X → p X.dual) :
    StarSubalgebra ℂ C(K, ℂ) where
  carrier := span p
  add_mem' := (span p).add_mem
  mul_mem' {a b} ha hb := by
    induction ha, hb using Submodule.span_induction₂ with
    | mem_mem a b ha hb => exact sub p (coeff_mul p ht a b ha hb)
    | zero_left => rw [zero_mul]; exact (span p).zero_mem
    | zero_right => rw [mul_zero]; exact (span p).zero_mem
    | add_left _ _ _ _ _ _ hx hy => rw [add_mul]; exact (span p).add_mem hx hy
    | add_right _ _ _ _ _ _ hx hy => rw [mul_add]; exact (span p).add_mem hx hy
    | smul_left _ _ _ _ _ hx => rw [smul_mul_assoc]; exact (span p).smul_mem _ hx
    | smul_right _ _ _ _ _ hx => rw [mul_smul_comm]; exact (span p).smul_mem _ hx
  algebraMap_mem' z :=
    sub p ⟨1, h1, FRep.isContinuous_one, z, LinearMap.id, fun _ => rfl⟩
  star_mem' {a} ha := by
    induction ha using Submodule.span_induction with
    | mem a ha => exact sub p (coeff_star p hd a ha)
    | zero => rw [star_zero]; exact (span p).zero_mem
    | add _ _ _ _ hx hy => rw [star_add]; exact (span p).add_mem hx hy
    | smul _ _ _ hx => rw [star_smul]; exact (span p).smul_mem _ hx

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] in
lemma dual_ext (X : FRep ℂ K) {v w : X} (h : ∀ l : X →ₗ[ℂ] ℂ, l v = l w) :
    v = w :=
  (Module.evalEquiv ℂ X).injective (LinearMap.ext h)

lemma dense_span (h1 : p 1) (ht : ∀ X Y, p X → p Y → p (X.tensor Y))
    (hd : ∀ X, p X → p X.dual) {I : Type} (X : I → FRep ℂ K) (hX : ∀ i, p (X i))
    (hc : ∀ i, (X i).IsContinuous)
    (hsep : ∀ g : K, (∀ i, (X i).ρ g = 1) → g = 1) :
    Dense (span p : Set C(K, ℂ)) := by
  let A := alg p h1 ht hd
  have h : A.SeparatesPoints := by
    intro g k hg
    by_contra! b
    apply hg
    rw [← mul_inv_eq_one]
    apply hsep
    intro i
    have : (X i).ρ g = (X i).ρ k := by
      refine LinearMap.ext fun v => dual_ext _ fun l => ?_
      let f : C(K, ℂ) := ⟨_, hc i v l⟩
      exact b f ⟨f, sub p ⟨_, hX i, hc i, v, l, fun _ => rfl⟩, rfl⟩
    rw [map_mul, this, ← map_mul, mul_inv_cancel, map_one]
  intro f
  change f ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A h]
  trivial

section

variable [MeasurableSpace K] [BorelSpace K]

local notation "μ" => haarProb K

/-- Averaging gives the needed Schur orthogonality. -/
lemma average {A X : FRep ℂ K} (ha : A.IsContinuous) (hx : X.IsContinuous)
    (l : A →ₗ[ℂ] ℂ) (v : X) :
    ∃ f : A.Hom X, ∀ (y : A) (m : X →ₗ[ℂ] ℂ),
      m (f y) = ∫ g, l (A.ρ g⁻¹ y) * m (X.ρ g v) ∂μ := by
  have hi (y : A) (m : X →ₗ[ℂ] ℂ) :
      Integrable (fun g => l (A.ρ g⁻¹ y) * m (X.ρ g v)) μ :=
    (((ha y l).comp continuous_inv).mul (hx v m)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  let d (y : A) : Module.Dual ℂ (Module.Dual ℂ X) :=
    { toFun := fun m => ∫ g, l (A.ρ g⁻¹ y) * m (X.ρ g v) ∂μ
      map_add' := by intros; simp only [LinearMap.add_apply, mul_add]; exact integral_add (hi ..) (hi ..)
      map_smul' := by intros; simp only [LinearMap.smul_apply, mul_smul_comm]; exact integral_smul _ _ }
  let f y := (Module.evalEquiv ℂ X).symm (d y)
  have hf y (m : X →ₗ[ℂ] ℂ) : m (f y) = ∫ g, l (A.ρ g⁻¹ y) * m (X.ρ g v) ∂μ := by
    change (Module.evalEquiv ℂ X) ((Module.evalEquiv ℂ X).symm (d y)) m = d y m
    rw [LinearEquiv.apply_symm_apply]
  let F : A →ₗ[ℂ] X :=
    { toFun := f
      map_add' := fun y z => dual_ext _ fun m => by
        simp only [hf, map_add, add_mul]
        exact integral_add (hi ..) (hi ..)
      map_smul' := fun c y => dual_ext _ fun m => by
        simp only [hf, map_smul, smul_mul_assoc]
        exact integral_smul _ _ }
  refine ⟨⟨F, fun k => LinearMap.ext fun y => dual_ext _ fun m => ?_⟩, hf⟩
  change m (f (A.ρ k y)) = (m ∘ₗ X.ρ k) (f y)
  rw [hf, hf, ← integral_mul_left_eq_self _ k]
  simp only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_rev,
    inv_mul_cancel_right]

lemma detect (hd : Dense (span p : Set C(K, ℂ))) (b : C(K, ℂ)) (hb : b 1 ≠ 0) :
    ∃ a, Coeff p a ∧ ∫ g, b g * a g ∂μ ≠ 0 := by
  have hi (a : C(K, ℂ)) : Integrable (fun g => b g * a g) μ :=
    (b.continuous.mul a.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  let F : C(K, ℂ) →ₗ[ℂ] ℂ :=
    { toFun a := ∫ g, b g * a g ∂μ
      map_add' := by intros; simp only [ContinuousMap.add_apply, mul_add]; exact integral_add (hi _) (hi _)
      map_smul' := by intros; simp only [ContinuousMap.smul_apply, mul_smul_comm]; exact integral_smul _ _ }
  have hc : Continuous F := by
    refine (F.mkContinuous ‖b‖ fun a => ?_).continuous
    simpa [F] using norm_integral_le_of_norm_le_const («μ» := μ) (f := fun g => b g * a g)
      (Filter.Eventually.of_forall fun g => (norm_mul_le _ _).trans
        (mul_le_mul (b.norm_coe_le_norm g) (a.norm_coe_le_norm g) (norm_nonneg _) (norm_nonneg _)))
  by_contra! h
  have hk : span p ≤ LinearMap.ker F := Submodule.span_le.mpr fun a ha => h a ha
  have hz : F (star b) = 0 :=
    (isClosed_eq hc continuous_const).closure_subset
      (closure_mono (s := span p) (t := {a | F a = 0}) hk (hd (star b)))
  change (∫ g, b g * starRingEnd ℂ (b g) ∂μ) = 0 at hz
  simp only [Complex.mul_conj, integral_complex_ofReal, Complex.ofReal_eq_zero] at hz
  have hsq : Continuous (fun g => Complex.normSq (b g)) :=
    Complex.continuous_normSq.comp b.continuous
  exact (integral_pos_of_integrable_nonneg_nonzero hsq
    (hsq.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ => Complex.normSq_nonneg _) (x := 1) (by simpa using hb)).ne' hz

end

public theorem compactGeneration : CompactGeneration where
  simple {K} _ _ _ _ _ p h1 ht hd he _ _ X hX hc hsep A ha hs := by
    borelize K
    have := hs.nontrivial
    obtain ⟨y, hy⟩ := exists_ne (0 : A)
    obtain ⟨l, hl⟩ : ∃ l : A →ₗ[ℂ] ℂ, l y ≠ 0 := by
      by_contra! h
      exact hy (dual_ext A fun l => by rw [h, map_zero])
    let b : C(K, ℂ) := ⟨fun g => l (A.ρ g⁻¹ y), (ha y l).comp continuous_inv⟩
    have hb : b 1 ≠ 0 := by simpa [b] using hl
    obtain ⟨a, ⟨Y, hY, h, v, m, hv⟩, hne⟩ :=
      detect p (dense_span p h1 ht hd X hX hc hsep) b hb
    simp only [hv] at hne
    obtain ⟨f, hf⟩ := average ha h l v
    have : m (f y) ≠ 0 := by rw [hf]; exact hne
    exact he Y A hY ⟨f, hs.injective (by rintro rfl; simp at this)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint

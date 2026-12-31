module

public import OAI.NumberTheory.Langlands.HilbRep.SmoothTensor
public import Mathlib.Analysis.LocallyConvex.Barrelled
import OAI.NumberTheory.Langlands.TensorRep
import OAI.NumberTheory.Langlands.TensorTotal
import OAI.Analysis.Langlands.HilbRepGram
import OAI.LieTheory.Langlands.Ops
import Mathlib.Analysis.Calculus.ContDiff.Basic
import OAI.NumberTheory.Langlands.HilbRep.Smoothing
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete

/-!
# Swapping axes in smooth tensor products
-/

public section

open Function Filter Topology

namespace OAI.NumberTheory.Langlands

lemma continuous_multilinear_barrelled
    {ι 𝕜 : Type*} [Finite ι] [DecidableEq ι] [NontriviallyNormedField 𝕜]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, UniformSpace (E i)] [∀ i, IsUniformAddGroup (E i)]
    [∀ i, ContinuousSMul 𝕜 (E i)] [∀ i, BarrelledSpace 𝕜 (E i)]
    [∀ i, FirstCountableTopology (E i)]
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]
    [IsUniformAddGroup F] [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F]
    (f : (∀ i, E i) → F)
    (h : ∀ i x, ∃ L : E i →L[𝕜] F, ∀ y, f (update x i y) = L y) :
    Continuous f := by
  let := Fintype.ofFinite ι
  suffices aux : ∀ (s : Finset ι) (x : ℕ → ∀ i, E i) (z), Tendsto x atTop (𝓝 z) →
      (∀ i ∉ s, ∀ n, x n i = z i) → Tendsto (f ∘ x) atTop (𝓝 (f z)) from
    SeqContinuous.continuous (fun _ _ hx => aux Finset.univ _ _ hx (by simp))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x z _ h
    rw [show x = fun _ => z from funext fun n => funext fun i => h i (by simp) n]
    exact tendsto_const_nhds
  | insert i s _ ih =>
    intro x z hx hfixed
    choose L hL using fun n => h i (x n)
    have ht (y) : Tendsto (fun n => L n y) atTop (𝓝 (f (update z i y))) := by
      simp_rw [← hL]
      refine ih (fun n => update (x n) i y) _ (hx.update i tendsto_const_nhds) ?_
      intro j hj n
      by_cases h : j = i
      · subst j
        simp
      rw [update_of_ne h, update_of_ne h, hfixed j (by simp [h,hj])]
    have he := (PolynormableSpace.banach_steinhaus (𝓕 := L)
      (fun y => (ht y).isVonNBounded_range 𝕜)).equicontinuous
    have ht' := ht (z i)
    rw [update_eq_self] at ht'
    refine ht'.congr_uniformity ?_
    intro U hU
    rw [mem_map]
    filter_upwards [(tendsto_pi_nhds.mp hx i).eventually (he (z i) U hU)] with n hn
    have hn' : (L n (z i), L n (x n i)) ∈ U := hn n
    rw [← hL n (x n i), update_eq_self] at hn'
    exact hn'

namespace HilbRep

open Analysis.Langlands LieTheory.Langlands

section
variable {ι : Type} [Finite ι] {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsMatrixLie (G i)]
  (π : ∀ i, HilbRep (G i))

noncomputable section

private def valML :=
  (tensorPure π).compContinuousLinearMap (fun i => (π i).sVal)

@[expose]
def smoothTensorPureML : MultilinearMap ℂ (fun i => (π i).Smooth) (tensor π).Smooth where
  toFun := smoothTensorPure π
  map_update_add' x i a b := by
    ext
    exact (valML π).map_update_add x i a b
  map_update_smul' x i c y := by
    ext
    exact (valML π).map_update_smul x i c y

theorem continuous_smoothTensorPure : Continuous (smoothTensorPure π) := by
  classical
  apply continuous_multilinear_barrelled (𝕜 := ℂ)
  intro i x
  refine ⟨⟨(smoothTensorPureML π).toLinearMap x i, ?_⟩, fun y => rfl⟩
  apply continuous_smooth_linearMap
  exact ((valML π).toContinuousLinearMap x i).continuous

@[expose]
def smoothTensorPureCLM :
    ContinuousMultilinearMap ℂ (fun i => (π i).Smooth) (tensor π).Smooth where
  toMultilinearMap := smoothTensorPureML π
  cont := continuous_smoothTensorPure π

end
end

section

open scoped InnerProductSpace

variable {ι κ : Type} [Finite ι] [Finite κ]
    {G : ι → κ → Type*} [∀ i j, Group (G i j)] [∀ i j, TopologicalSpace (G i j)]
    [∀ i j, IsMatrixLie (G i j)] (π : ∀ i j, HilbRep (G i j))

theorem exists_swap_tensor :
    ∃ L : tensor (fun i => tensor (π i)) →L[ℂ] tensor (fun j => tensor (π · j)),
      (∀ x : ∀ i j, π i j,
        L (tensorPure _ (fun i => tensorPure (π i) (x i))) =
          tensorPure _ (fun j => tensorPure (π · j) (x · j))) ∧
      ∀ g y, (tensor (fun j => tensor (π · j))).ρ g (L y) =
        L ((tensor (fun i => tensor (π i))).ρ (fun i j => g j i) y) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let R i := tensor (π i)
  let C j := tensor (π · j)
  let f (x : ∀ i j, π i j) := tensorPure R (fun i => tensorPure (π i) (x i))
  let h (x : ∀ i j, π i j) := tensorPure C (fun j => tensorPure (π · j) (x · j))
  have hd : Dense (Submodule.span ℂ (Set.range f) : Set (tensor R)) :=
    HilbTensor.dense_pure_of_total (fun i => tensorPure (π i)) (fun i => dense_tensorPure _)
  obtain ⟨T, hT⟩ := extend_gram f h hd (fun x y => by
    calc
      _ = ∏ i, ∏ j, ⟪x i j, y i j⟫_ℂ :=
        (inner_tensorPure R _ _).trans (Finset.prod_congr rfl fun i _ => inner_tensorPure (π i) _ _)
      _ = ∏ j, ∏ i, ⟪x i j, y i j⟫_ℂ := Finset.prod_comm
      _ = _ := ((inner_tensorPure C _ _).trans
        (Finset.prod_congr rfl fun j _ => inner_tensorPure (π · j) _ _)).symm)
  let L := T.toContinuousLinearMap
  refine ⟨L, hT, fun g y => ?_⟩
  let g' := fun i j => g j i
  suffices ((tensor C).ρ g).comp L = L.comp ((tensor R).ρ g') from
    DFunLike.congr_fun this y
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨x, rfl⟩
  let x' i j := (π i j).ρ (g j i) (x i j)
  have h₁ : (tensor C).ρ g (h x) = h x' := by
    exact (ρ_tensorPure C _ _).trans
      (congrArg (tensorPure C) (funext fun j => ρ_tensorPure (π · j) _ _))
  have h₂ : (tensor R).ρ g' (f x) = f x' := by
    exact (ρ_tensorPure R _ _).trans
      (congrArg (tensorPure R) (funext fun i => ρ_tensorPure (π i) _ _))
  change (tensor C).ρ _ (T (f x)) = T ((tensor R).ρ g' (f x))
  rw [hT, h₁, h₂, hT]

theorem exists_swap_smoothTensor :
    ∃ L : (tensor (fun i => tensor (π i))).Smooth →L[ℂ]
        (tensor (fun j => tensor (π · j))).Smooth,
      ∀ x : ∀ i j, (π i j).Smooth,
        L (smoothTensorPure _ (fun i => smoothTensorPure (π i) (x i))) =
          smoothTensorPure _ (fun j => smoothTensorPure (π · j) (x · j)) := by
  let R := tensor (fun i => tensor (π i))
  let C := tensor (fun j => tensor (π · j))
  obtain ⟨T, hT, he⟩ := exists_swap_tensor π
  obtain ⟨L, hL⟩ := C.exists_smooth_lift (T.comp R.sVal) (fun v => by
    let φ : (∀ j i, G i j) →ₜ* (∀ i j, G i j) :=
      { toFun := fun g i j => g j i
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        continuous_toFun := by fun_prop }
    have h := IsC.comp_hom v.property φ
    rw [show (fun g => C.ρ g ((T.comp R.sVal) v)) =
        (fun g => T (R.ρ (φ g) v.val)) from funext fun g => he g v.val]
    exact h.postcomp (T.restrictScalars ℝ).contDiff)
  refine ⟨L, fun x => ?_⟩
  ext
  exact (hL _).trans (hT (fun i j => (x i j).val))

end

end HilbRep
end OAI.NumberTheory.Langlands

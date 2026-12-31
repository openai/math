module

public import OAI.NumberTheory.Langlands.TensorRep
public import OAI.NumberTheory.Langlands.HilbRep.Vector
public import OAI.NumberTheory.Langlands.LieInstance
public import OAI.NumberTheory.Langlands.HilbRep.SmoothTo
import OAI.NumberTheory.Langlands.SmoothOrder
import OAI.NumberTheory.Langlands.HilbRep.Smoothing
import OAI.NumberTheory.Langlands.HilbRep.SmoothPlot
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.CompactLieBasic

/-!
# Tensoring maps on smooth vectors

Any continuous linear maps from smooth spaces to Hilbert spaces induce
a continuous linear map from the smooth space of the tensor product
to the Hilbert tensor product. We use finite-order decomposition, also
yielding uniform bounds for pointwise bounded families. For intertwiners
this gives tensoring of dense smooth quotients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open LieTheory LieTheory.Langlands

open Function

variable {ι : Type} [Finite ι] {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsMatrixLie (G i)]
  (π : ∀ i, HilbRep (G i))

/-- Smooth pure vectors. -/
def smoothTensorPure (x : ∀ i, (π i).Smooth) : (tensor π).Smooth where
  val := tensorPure π (fun i => x i)
  property := by
    let := Fintype.ofFinite ι
    change Langlands.Smooth (fun g => (tensor π).ρ g (tensorPure π (fun i => x i)))
    rw [funext (fun g => ρ_tensorPure π g (fun i => x i))]
    have h : Langlands.Smooth (fun (g : ∀ i, G i) i => (π i).ρ (g i) (x i)) :=
      isC_pi.mpr fun i => (x i).property.comp_hom
        ⟨Pi.evalMonoidHom G i, continuous_apply i⟩
    exact h.postcomp ((tensorPure π).restrictScalars ℝ).contDiff

lemma val_smoothTensorPure (x) :
    (smoothTensorPure π x).val = tensorPure π (fun i => x i) := rfl

lemma sρ_smoothTensorPure (g) (x) :
    (tensor π).sρ g (smoothTensorPure π x) =
      smoothTensorPure π (fun i => (π i).sρ (g i) (x i)) :=
  Smooth.ext (ρ_tensorPure π _ _)

lemma dense_smoothTensorPure :
    Dense (Submodule.span ℂ (Set.range (smoothTensorPure π)) : Set (tensor π).Smooth) := by
  apply dense_smooth
  · intro g
    let S := Submodule.span ℂ (Set.range (smoothTensorPure π))
    change Submodule.span _ _ ≤ S.comap ((tensor π).sρ g).toLinearMap
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    apply Submodule.subset_span
    exact ⟨_, (sρ_smoothTensorPure π g x).symm⟩
  · change Dense ((Submodule.map (tensor π).sVal.toLinearMap _) : Set (tensor π))
    rw [Submodule.map_span, ← Set.range_comp]
    exact HilbTensor.dense_pure_of_total (fun i => (π i).sVal)
      (fun i => (π i).denseRange_sVal.mono Submodule.subset_span)

lemma exists_smoothTensorPure_dρ [DecidableEq ι] (i : ι) (X : LieAlg (G i)) :
    ∃ Y : LieAlg (∀ i, G i), ∀ x, (tensor π).dρ Y (smoothTensorPure π x) =
      smoothTensorPure π (update x i ((π i).dρ X (x i))) := by
  let φ : G i →ₜ* ∀ j, G j := ⟨MonoidHom.mulSingle G i, continuous_mulSingle i⟩
  refine ⟨LieAlg.map φ X, fun x => Smooth.ext ?_⟩
  let L := ((tensorPure π).toContinuousLinearMap (fun j => x j) i).restrictScalars ℝ
  have h := (tensor π).hasDerivAt_dρ (LieAlg.map φ X) (smoothTensorPure π x)
  have hl := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((π i).hasDerivAt_dρ X (x i))
  have he (t : ℝ) : (tensor π).ρ (LieAlg.exp (t • LieAlg.map φ X)) (smoothTensorPure π x).val =
      L ((π i).ρ (LieAlg.exp (t • X)) (x i)) := by
    rw [← map_smul, LieAlg.exp_map, val_smoothTensorPure, ρ_tensorPure]
    apply congrArg (tensorPure π)
    change (fun j => (π j).ρ (Pi.mulSingle i _ j) _) = _
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  simp_rw [he] at h
  rw [h.unique hl, val_smoothTensorPure]
  apply congrArg (tensorPure π)
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [hj]

private lemma pi_list_induction {α : ι → Type*} [DecidableEq ι]
    (P : (∀ i, List (α i)) → Prop) (hn : P (fun _ => []))
    (hc : ∀ xs i x, P xs → P (update xs i (x :: xs i))) (xs) : P xs := by
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, P (fun i => if i ∈ s then xs i else []) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    let ys := fun j => if j ∈ s then xs j else []
    have h (l) : P (update ys i l) := by
      induction l with
      | nil =>
        have he : [] = ys i := (ite_eq_right hi).symm
        rw [he, update_eq_self]
        exact ih
      | cons x l ihl =>
        simpa using hc _ i x ihl
    convert h (xs i) using 1
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [ys, hj]

lemma exists_smoothTensorPure_dρs (xs : ∀ i, List (LieAlg (G i))) :
    ∃ ys, ∀ x, (tensor π).dρs ys (smoothTensorPure π x) =
      smoothTensorPure π (fun i => (π i).dρs (xs i) (x i)) := by
  classical
  refine pi_list_induction (P := fun xs => ∃ ys, ∀ x,
    (tensor π).dρs ys (smoothTensorPure π x) =
      smoothTensorPure π (fun i => (π i).dρs (xs i) (x i))) ?_ ?_ xs
  · exact ⟨[], fun _ => rfl⟩
  · rintro xs i X ⟨ys, hys⟩
    obtain ⟨Y, hY⟩ := exists_smoothTensorPure_dρ π i X
    refine ⟨Y :: ys, fun x => ?_⟩
    rw [dρs_cons, hys, hY]
    apply congrArg (smoothTensorPure π)
    funext j
    by_cases hj : j = i
    · subst j; simp [dρs_cons]
    · simp [hj]

section

variable {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

lemma exists_bounded_smoothTensorMap {κ : Type*}
    (T : ∀ i, κ → (π i).Smooth →L[ℂ] E i)
    (hb : ∀ i x, BddAbove (Set.range fun a => ‖T i a x‖)) :
    ∃ L : κ → (tensor π).Smooth →L[ℂ] HilbTensor E,
      (∀ v, BddAbove (Set.range fun a => ‖L a v‖)) ∧
      ∀ a x, L a (smoothTensorPure π x) = HilbTensor.pure E (fun i => T i a (x i)) := by
  classical
  let := Fintype.ofFinite ι
  choose s C A hC hA h using fun i => (π i).exists_uniform_eq_sum_dρs (T i) (hb i)
  choose y hy using exists_smoothTensorPure_dρs π
  let D xs := (tensor π).sVal.comp ((tensor π).dρs (y xs))
  let B a (xs : ∀ i, List (LieAlg (G i))) := HilbTensor.map (fun i => A i a (xs i))
  refine ⟨fun a => ∑ xs ∈ Fintype.piFinset s, (B a xs).comp (D xs), ?_, ?_⟩
  · intro v
    refine ⟨∑ xs ∈ Fintype.piFinset s, (∏ i, C i) * ‖D xs v‖, ?_⟩
    rintro _ ⟨a, rfl⟩
    simp only [sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun xs _ => ?_)
    exact (B a xs).le_of_opNorm_le ((HilbTensor.norm_map_le _).trans
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hA i _ _))) _
  · intro a x
    rw [sum_apply, funext (fun i => h i a (x i)),
      (HilbTensor.pure E).map_sum_finset (fun i xs => A i a xs ((π i).dρs xs (x i))) s]
    refine Finset.sum_congr rfl fun xs _ => ?_
    simp only [ContinuousLinearMap.comp_apply, D, hy]
    exact HilbTensor.map_pure _ _

lemma exists_smoothTensorMap (T : ∀ i, (π i).Smooth →L[ℂ] E i) :
    ∃ L : (tensor π).Smooth →L[ℂ] HilbTensor E,
      ∀ x, L (smoothTensorPure π x) = HilbTensor.pure E (fun i => T i (x i)) := by
  obtain ⟨L, -, h⟩ := exists_bounded_smoothTensorMap π (fun i (_ : Unit) => T i)
    (fun _ _ => (Set.finite_range _).bddAbove)
  exact ⟨L (), h ()⟩

end

lemma exists_bounded_smoothTensorScalar {κ : Type*}
    (T : ∀ i, κ → (π i).Smooth →L[ℂ] ℂ)
    (hb : ∀ i x, BddAbove (Set.range fun a => ‖T i a x‖)) :
    ∃ L : κ → (tensor π).Smooth →L[ℂ] ℂ,
      (∀ v, BddAbove (Set.range fun a => ‖L a v‖)) ∧
      ∀ a x, L a (smoothTensorPure π x) = ∏ᶠ i, T i a (x i) := by
  let := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := HilbTensor.exists_isometry (E := fun _ : ι => ℂ)
    (fun x => ∏ i, x i) (fun x y => by simp [RCLike.inner_apply, Finset.prod_mul_distrib])
  obtain ⟨L, hb', h⟩ := exists_bounded_smoothTensorMap π T hb
  refine ⟨fun a => e.toContinuousLinearMap.comp (L a), fun v => ?_, fun a x => ?_⟩
  · change BddAbove (Set.range fun a => ‖e (L a v)‖)
    simpa only [e.norm_map] using hb' v
  · change e (L a _) = _
    rw [h, he, finprod_eq_prod_of_fintype]

variable (σ : ∀ i, HilbRep (G i))

lemma exists_smoothTensorMap_intertwiner
    (T : ∀ i, (π i).Smooth →L[ℂ] (σ i).Smooth)
    (h : ∀ i g v, T i ((π i).sρ g v) = (σ i).sρ g (T i v)) :
    ∃ L : (tensor π).Smooth →L[ℂ] (tensor σ).Smooth,
      (∀ g v, L ((tensor π).sρ g v) = (tensor σ).sρ g (L v)) ∧
      ∀ x, L (smoothTensorPure π x) = smoothTensorPure σ (fun i => T i (x i)) := by
  obtain ⟨L, hL⟩ := exists_smoothTensorMap π (fun i => (σ i).sVal.comp (T i))
  have he (g) : L.comp ((tensor π).sρ g) = ((tensor σ).ρ g).comp L := by
    refine ContinuousLinearMap.ext_on (dense_smoothTensorPure π) ?_
    rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      sρ_smoothTensorPure, hL, hL]
    simp only [ContinuousLinearMap.comp_apply, h]
    exact (ρ_tensorPure σ g _).symm
  have he' (g) (v) : L ((tensor π).sρ g v) = (tensor σ).ρ g (L v) :=
    DFunLike.congr_fun (he g) v
  have hs (v) : Langlands.Smooth (fun g => (tensor σ).ρ g (L v)) := by
    simp_rw [← he']
    exact (tensor π).orbit_clm_smooth L v
  obtain ⟨M, hM⟩ := (tensor σ).exists_smooth_lift L hs
  refine ⟨M, fun g v => Smooth.ext ?_, fun x => Smooth.ext ((hM _).trans (hL x))⟩
  exact (hM _).trans ((he' g v).trans (congrArg _ (hM v).symm))

variable {π σ} in
lemma SmoothTo.tensor (h : ∀ i, (π i).SmoothTo (σ i)) :
    (tensor π).SmoothTo (tensor σ) := by
  choose T hd he using h
  obtain ⟨L, hL, hp⟩ := exists_smoothTensorMap_intertwiner π σ T he
  refine ⟨L, (HilbRep.tensor σ).dense_smooth (S := L.range) ?_ ?_, hL⟩
  · rintro g _ ⟨v, rfl⟩
    exact ⟨_, hL g v⟩
  · let f (i) := (σ i).sVal ∘ T i
    have hf (i) : DenseRange (f i) :=
      (σ i).denseRange_sVal.comp (hd i) (σ i).sVal.continuous
    refine (HilbTensor.dense_pure_of_total f
      (fun i => (hf i).mono Submodule.subset_span)).mono ?_
    change Submodule.span ℂ _ ≤ L.range.map (HilbRep.tensor σ).sVal.toLinearMap
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨_, hp x⟩, rfl⟩

end OAI.NumberTheory.Langlands.HilbRep

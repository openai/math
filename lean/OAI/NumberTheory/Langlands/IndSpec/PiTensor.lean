module

public import OAI.NumberTheory.Langlands.IndSpec.Pi
public import OAI.NumberTheory.Langlands.HilbRepTensor
import OAI.NumberTheory.Langlands.HilbTensor.ContinuousTensor
import OAI.NumberTheory.Langlands.IndSpec.Projection
import OAI.NumberTheory.Langlands.TensorRep
import OAI.NumberTheory.Langlands.TensorTotal
import OAI.NumberTheory.Langlands.GNS
import OAI.NumberTheory.Langlands.Continuity

/-!
# Induction and external tensor products

Use pure tensor continuous sections as total families on both sides.
Totality on the product-induction side is proved on compact-model
continuous sections, via factorization of the averaging projector.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace OAI.NumberTheory.Langlands.IndSpec

open MeasureTheory.Langlands

open HilbRep

variable {ι : Type} [Fintype ι] {G M P : ι → Type}
  [∀ i, Group (G i)] [∀ i, Group (M i)] [∀ i, Group (P i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, IsMatrixLie (G i)] [∀ i, IsMatrixLie (M i)]
  {s : ∀ i, IndSpec (G i) (P i) (M i)} (τ : ∀ i, HilbRep (M i))

def pureSect (f : ∀ i, (s i).sections (τ i)) : (pi s).sections (tensor τ) :=
  ⟨fun g => tensorPure τ (fun i => (f i).val (g i)),
    (tensorPure τ).cont.comp (continuous_pi fun i =>
      (f i).property.1.comp (continuous_apply i)),
    fun p g => by
      rw [ρ_tensorPure, pi_half, Complex.ofReal_prod, ← (tensorPure τ).map_smul_univ]
      exact congrArg (tensorPure τ) (funext fun i => (f i).property.2 _ _)⟩

variable [∀ i, (s i).CompactSound] [(pi s).CompactSound]

lemma inner_pureSect (f f' : ∀ i, (s i).sections (τ i)) :
    ⟪(pi s).encode (tensor τ) (pureSect τ f),
      (pi s).encode (tensor τ) (pureSect τ f')⟫_ℂ =
      ∏ i, ⟪(s i).encode _ (f i), (s i).encode _ (f' i)⟫_ℂ := by
  let : ∀ i, MeasurableSpace (s i).K := fun _ => borel _
  have : ∀ i, BorelSpace (s i).K := fun _ => ⟨rfl⟩
  have := fun i => (s i).compact
  rw [((pi s).compactModel _).inner_eq, kMean_pi]
  simp_rw [fun i => ((s i).compactModel _).inner_eq, kMean_eq]
  rw [← integral_fintype_prod_eq_prod]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun _ => inner_tensorPure τ _ _))

variable [∀ i, TopologicalSpace (P i)] [∀ i, IsMatrixLie (P i)]
  (d : ∀ i, (s i).Geometry)

include d

local notation "Sp" => pi s
local notation "E" => (fun i => V (τ i))

lemma projection_pure [CompactSpace (Sp).K] :
    ∃ L : C((Sp).K, tensor τ) →L[ℂ] (Sp).onK (tensor τ),
      Function.Surjective L ∧ ∀ (f : ∀ i, C((s i).K, τ i)), ∃ g,
        L (HilbTensor.pureCont (kPi s).symm E f) =
          (Sp).restrEquiv _ (pureSect τ g) := by
  have := fun i => (s i).compact
  have := fun i => (d i).compact_H
  have := (geometry_pi d).compact_H
  have : ∀ i, SecondCountableTopology (s i).H :=
    fun _ => Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : ∀ i, MeasurableSpace (s i).H := fun _ => borel _
  have : ∀ i, BorelSpace (s i).H := fun _ => ⟨rfl⟩
  borelize ((Sp).H : Type)
  obtain ⟨L, hL, hp⟩ := (geometry_pi d).projection (tensor τ)
  choose A _ hA using fun i => (d i).projection (τ i)
  refine ⟨L, hL, fun f =>
    ⟨fun i => ((s i).restrEquiv _).symm (A i (f i)), Subtype.ext (ContinuousMap.ext ?_)⟩⟩
  intro k
  rw [hp, subgroup_integral _ (hPi s) rfl (fun _ _ => rfl), restrEquiv_apply]
  let x := (kPi s).symm k
  let μ i := haarProb (s i).H
  let F i (h : (s i).H) := (τ i).ρ ((s i).proj h) (f i (((s i).incl h)⁻¹ * x i))
  have cF i : Continuous (F i) := (τ i).continuous_ρ_apply
    ((d i).proj.comp continuous_subtype_val)
    ((f i).continuous.comp ((d i).continuous_incl.inv.mul continuous_const))
  calc
    _ = ∫ y, tensorPure τ (fun i => F i (y i)) ∂Measure.pi μ :=
      integral_congr_ae (Filter.Eventually.of_forall (fun y =>
        ρ_tensorPure τ _ (fun i => f i (((s i).incl (y i))⁻¹ * x i))))
    _ = tensorPure τ (fun i => ∫ h, F i h ∂μ i) := HilbTensor.integral_pure E μ F cF
    _ = _ := by
      refine congrArg (tensorPure τ) (funext fun i => ?_)
      exact (hA i (f i) (x i)).symm.trans ((s i).restrEquiv_symm_apply ..).symm

lemma dense_pureSect :
    Dense (Submodule.span ℂ (Set.range (fun f => (Sp).encode (tensor τ) (pureSect τ f))) :
      Set ((Sp).ind (tensor τ))) := by
  have := (Sp).compact
  have := fun i => (s i).compact
  obtain ⟨L, hs, hL⟩ := projection_pure τ d
  let W := Submodule.span ℂ (Set.range (fun f => (Sp).encode (tensor τ) (pureSect τ f)))
  intro x
  change x ∈ W.topologicalClosure
  refine ((Sp).encodeK_dense _).induction_on x W.isClosed_topologicalClosure (fun F => ?_)
  obtain ⟨y, rfl⟩ := hs F
  exact HilbTensor.pureCont_induction (kPi s).symm E
    (W.topologicalClosure.comap (((Sp).encodeK _).comp L).toLinearMap)
    (W.isClosed_topologicalClosure.preimage (((Sp).encodeK _).comp L).continuous)
    (fun f => by
      obtain ⟨g, hg⟩ := hL f
      change (Sp).encodeK _ (L _) ∈ W.topologicalClosure
      rw [hg, encodeK_restrEquiv]
      exact W.le_topologicalClosure (Submodule.subset_span ⟨_, rfl⟩)) y

/-- Induction commutes with external tensor products. -/
public theorem isIso_pi_ind :
    ((pi s).ind (tensor τ)).IsIso (tensor (fun i => (s i).ind (τ i))) := by
  let σ i := (s i).ind (τ i)
  let y (f : ∀ i, (s i).sections (τ i)) := fun i => (s i).encode _ (f i)
  refine isIso_of_gram _ (fun f => tensorPure σ (y f)) (dense_pureSect τ d)
    ?_ (fun f f' => (inner_pureSect τ f f').trans (inner_tensorPure σ _ _).symm) ?_
  · exact HilbTensor.dense_pure_of_total (fun i => (s i).encode (τ i))
      (fun i => ((s i).compactModel _).dense.mono Submodule.subset_span)
  · intro g f
    refine ⟨fun i => (s i).shift _ (g i) (f i), (Sp).encode_shift _ g (pureSect τ f), ?_⟩
    rw [ρ_tensorPure]
    exact congrArg (tensorPure σ) (funext fun i => (s i).encode_shift ..)

end OAI.NumberTheory.Langlands.IndSpec

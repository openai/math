module

public import OAI.NumberTheory.Langlands.HilbRepTensor
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.Pi
import OAI.NumberTheory.Langlands.HilbTensor.TensorBasic
import OAI.NumberTheory.Langlands.IndSpec.Projection
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Continuous functions valued in Hilbert tensor products

Density on compact product spaces, and product integrals.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbTensor

variable {ι : Type} [Fintype ι] {K : Type} [TopologicalSpace K] [CompactSpace K]
  {X : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
  (e : K ≃ₜ (∀ i, X i))

def sep (φ : ∀ i, C(X i, ℂ)) : C(K, ℂ) :=
  ⟨fun k => ∏ i, φ i (e k i), continuous_finsetProd _ fun i _ =>
    (φ i).continuous.comp ((continuous_apply i).comp e.continuous)⟩

lemma dense_sep [∀ i, T2Space (X i)] :
    Dense (Submodule.span ℂ (Set.range (sep e)) : Set C(K, ℂ)) := by
  classical
  let W := Submodule.span ℂ (Set.range (sep e))
  have hm {f g} (hf : f ∈ W) (hg : g ∈ W) : f*g ∈ W := by
    induction hf, hg using Submodule.span_induction₂ with
    | mem_mem f g hf hg =>
      obtain ⟨φ,rfl⟩ := hf
      obtain ⟨ψ,rfl⟩ := hg
      exact Submodule.subset_span ⟨φ*ψ, ContinuousMap.ext fun k =>
        Finset.prod_mul_distrib⟩
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ hx hy => rw [add_mul]; exact W.add_mem hx hy
    | add_right _ _ _ _ _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
    | smul_left _ _ _ _ _ h => rw [smul_mul_assoc]; exact W.smul_mem _ h
    | smul_right _ _ _ _ _ h => rw [mul_smul_comm]; exact W.smul_mem _ h
  have hs {f} (hf : f ∈ W) : star f ∈ W := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨φ,rfl⟩ := hf
      exact Submodule.subset_span ⟨star φ, ContinuousMap.ext fun k =>
        (star_prod ..).symm⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [star_add]; exact W.add_mem hx hy
    | smul _ _ _ hx => rw [star_smul]; exact W.smul_mem _ hx
  have ho : 1 ∈ W := Submodule.subset_span
    ⟨1, ContinuousMap.ext (by simp [sep])⟩
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { carrier := W
      add_mem' := W.add_mem
      mul_mem' := hm
      algebraMap_mem' := fun c => by rw [Algebra.algebraMap_eq_smul_one]; exact W.smul_mem _ ho
      star_mem' := hs }
  intro f
  change f ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A]
  · trivial
  intro x y h
  obtain ⟨i, hi⟩ : ∃ i, e x i ≠ e y i := not_forall.mp (fun h' => h (e.injective (funext h')))
  obtain ⟨g, hx, hy, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.mpr hi)
  let G : C(X i, ℂ) := ⟨_, Complex.continuous_ofReal.comp g.continuous⟩
  let φ : ∀ i, C(X i, ℂ) := Function.update 1 i G
  refine ⟨_, ⟨sep e φ, (show sep e φ ∈ W from Submodule.subset_span ⟨_, rfl⟩), rfl⟩, ?_⟩
  have he k : sep e φ k = g (e k i) := by
    change ∏ i, φ i (e k i) = _
    rw [Fintype.prod_eq_single i]
    · simp [φ, G]
    · intro j hj; simp [φ, hj]
  dsimp only
  rw [he, he, show g _ = 0 from hx rfl, show g _ = 1 from hy rfl]
  simp

variable (E : ι → Type) [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)]

@[expose] public def pureCont (f : ∀ i, C(X i, E i)) : C(K, HilbTensor E) :=
  ⟨fun k => pure E (fun i => f i (e k i)),
    (pure E).cont.comp (continuous_pi fun i =>
      (f i).continuous.comp ((continuous_apply i).comp e.continuous))⟩

omit [∀ i, CompactSpace (X i)] [CompactSpace K] in
lemma pure_sep (φ : ∀ i, C(X i, ℂ)) (v : ∀ i, E i) :
    sep e φ • ContinuousMap.const K (pure E v) =
      pureCont e E (fun i => φ i • ContinuousMap.const _ (v i)) :=
  ContinuousMap.ext fun k => ((pure E).map_smul_univ (fun i => φ i (e k i)) v).symm

/-- A closed subspace containing the pure tensor functions contains every vector. -/
public lemma pureCont_induction [∀ i, T2Space (X i)]
    (W : Submodule ℂ C(K, HilbTensor E)) (h : IsClosed (W : Set C(K, HilbTensor E)))
    (hp : ∀ f, pureCont e E f ∈ W) (x : C(K, HilbTensor E)) :
    x ∈ W := by
  refine IndSpec.simple_induction (· ∈ W) h W.zero_mem (fun _ _ => W.add_mem)
    denseRange_id ?_ x
  intro φ u
  change φ • ContinuousMap.const K u ∈ W
  let L : HilbTensor E →ₗ[ℂ] C(K, HilbTensor E) :=
    { toFun v := φ • ContinuousMap.const K v
      map_add' v w := ContinuousMap.ext fun _ => smul_add ..
      map_smul' c v := ContinuousMap.ext fun _ => smul_comm _ c v }
  have cL : Continuous L :=
    (ContinuousMap.curry ⟨_, (φ.continuous.comp continuous_snd).smul continuous_fst⟩).continuous
  suffices hw : Submodule.span ℂ (Set.range (pure E)) ≤ W.comap L from
    closure_minimal (show _ ⊆ (W.comap L : Set (HilbTensor E)) from hw) (h.preimage cL) (dense_pure E u)
  rw [Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  let T : C(K, ℂ) →ₗ[ℂ] C(K, HilbTensor E) :=
    { toFun ψ := ψ • ContinuousMap.const K (pure E v)
      map_add' _ _ := add_smul ..
      map_smul' c ψ := ContinuousMap.ext fun k => smul_assoc c (ψ k) (pure E v) }
  have cT : Continuous T :=
    (ContinuousMap.curry ⟨_, continuous_eval.smul continuous_const⟩).continuous
  suffices hw : Submodule.span ℂ (Set.range (sep e)) ≤ W.comap T from
    closure_minimal (show _ ⊆ (W.comap T : Set C(K, ℂ)) from hw) (h.preimage cT) (dense_sep e φ)
  rw [Submodule.span_le]
  rintro _ ⟨ψ, rfl⟩
  change sep e ψ • ContinuousMap.const K (pure E v) ∈ W
  rw [pure_sep]
  exact hp _

variable [∀ i, CompleteSpace (E i)] [∀ i, SecondCountableTopology (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

lemma integralR {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [CompactSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → F} (hf : Continuous f) (z : F) :
    ⟪z, ∫ y, f y ∂ν⟫_ℂ = ∫ y, ⟪z, f y⟫_ℂ ∂ν :=
  ((innerSL ℂ z).integral_comp_comm
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

public lemma integral_pure (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (f : ∀ i, X i → E i) (hf : ∀ i, Continuous (f i)) :
    (∫ x, pure E (fun i => f i (x i)) ∂Measure.pi μ) =
      pure E (fun i => ∫ y, f i y ∂μ i) := by
  refine ext_inner E fun z => ?_
  apply (starRingEnd ℂ).injective
  rw [inner_conj_symm, inner_conj_symm, integralR, inner_pure]
  · simp_rw [inner_pure, integralR (hf _)]
    exact integral_fintype_prod_eq_prod (fun i y => ⟪z i, f i y⟫_ℂ)
  · exact (pure E).cont.comp (continuous_pi fun i => (hf i).comp (continuous_apply i))

end OAI.NumberTheory.Langlands.HilbTensor

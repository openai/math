module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Peak

/-!
# Peak preservation under splitting
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Set Filter Topology

variable {X I : Type*} {F : Ultrafilter I} {K : Set (X → ℝ)} {p : X → ℝ}
variable {a b : I → ℝ} {u v : ℝ} {c d : I → X → ℝ}

/-- Weighted element. -/
@[expose] def IsWeighted (K : Set (X → ℝ)) (a : ℝ) (c : X → ℝ) : Prop :=
  0 ≤ a ∧ ∃ q ∈ K, ∀ x, c x = a * q x

theorem weighted_limit (hK : IsCompact K)
    (ha : Tendsto a F (𝓝 u)) (hc : ∀ i, IsWeighted K (a i) (c i)) :
    ∃ q ∈ K, ∀ x, Tendsto (fun i => c i x) F (𝓝 (u * q x)) := by
  choose f hf eq using fun i => (hc i).2
  obtain ⟨q,hq,h⟩ : ∃ q ∈ K, Tendsto f F (𝓝 q) := by
    apply isCompact_iff_ultrafilter_le_nhds.mp hK (f := F.map f)
    exact le_principal_iff.mpr (show ∀ᶠ i in (F : Filter I), f i ∈ K from .of_forall hf)
  refine ⟨q,hq, fun x => ?_⟩
  simp_rw [eq]
  exact ha.mul (tendsto_pi_nhds.mp h x)

/-- If a sequence converging to a peak is dominated by a sum of weighted elements,
then both terms converge to the peak (weighted). -/
theorem IsPeak.split (hp : IsPeak K p) (hK : IsCompact K)
    (ha : Tendsto a F (𝓝 u)) (hb : Tendsto b F (𝓝 v))
    (hc : ∀ i, IsWeighted K (a i) (c i)) (hd : ∀ i, IsWeighted K (b i) (d i))
    {s : I → X → ℝ} (hs : ∀ x, Tendsto (fun i => s i x) F (𝓝 ((u+v) * p x)))
    (hi : ∀ i x, s i x ≤ c i x + d i x) :
    (∀ x, Tendsto (fun i => c i x) F (𝓝 (u * p x))) ∧
    (∀ x, Tendsto (fun i => d i x) F (𝓝 (v * p x))) := by
  have hu := ge_of_tendsto' ha (fun i => (hc i).1)
  have hv := ge_of_tendsto' hb (fun i => (hd i).1)
  obtain ⟨q,hq,h⟩ := weighted_limit hK ha hc
  obtain ⟨r,hr,g⟩ := weighted_limit hK hb hd
  have e := hp.eq_of_avg hq hr hu hv (fun x =>
    le_of_tendsto_of_tendsto' (hs x) ((h x).add (g x)) (fun i => hi i x))
  exact ⟨fun x => by rw [← (e x).1]; exact h x, fun x => by rw [← (e x).2]; exact g x⟩

theorem ultra_of_mem_closure_range {Y : Type*} [TopologicalSpace Y] {f : I → Y} {y : Y}
    (h : y ∈ closure (range f)) : ∃ U : Ultrafilter I, Tendsto f U (𝓝 y) := by
  have : NeBot (comap f (𝓝 y)) := comap_neBot_iff.mpr (by
    intro t ht
    obtain ⟨_,ht,i,rfl⟩ := mem_closure_iff_nhds.mp h t ht
    exact ⟨i,ht⟩)
  exact ⟨.of _, map_le_iff_le_comap.mpr (Ultrafilter.of_le _)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve

module

import Mathlib.Topology.MetricSpace.Lipschitz
public import OAI.NumberTheory.Langlands.Convergence

/-!
# Steady families

Asymptotic equicontinuity together with eventual uniform boundedness.
For passing joint Jensen tests (with tight mean) through limits.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Rack

open Filter Topology

variable {I Ω : Type*} [TopologicalSpace Ω]

variable {X Y : I → Type*} [∀ i, PseudoMetricSpace (X i)]
  [∀ i, PseudoMetricSpace (Y i)]

/-- Family regular enough for commuting limits through tight means.
Use diameter for the bound since phrases should not depend on choice of origin.
-/
structure Steady (l : Filter I) (x : ∀ i, Ω → X i) : Prop where
  diam : ∃ C, ∀ᶠ i in l, ∀ s t, dist (x i s) (x i t) ≤ C
  equi : EquiRes l x

namespace Steady

variable {l : Filter I} {x : ∀ i, Ω → X i} {y : ∀ i, Ω → Y i}

lemma prodMk (hx : Steady l x) (hy : Steady l y) :
    Steady l (fun i s ↦ (x i s,y i s)) where
  diam := by
    obtain ⟨C,h⟩ := hx.diam
    obtain ⟨D,k⟩ := hy.diam
    refine ⟨max C D,?_⟩
    filter_upwards [h,k] with i h k s t
    exact max_le_max (h s t) (k s t)
  equi s ε h := by
    obtain ⟨_,a,b⟩ := hx.equi s ε h
    obtain ⟨_,c,d⟩ := hy.equi s ε h
    refine ⟨_, inter_mem a c, ?_⟩
    filter_upwards [b,d] with i b d t ht
    exact max_le (b _ ht.1) (d _ ht.2)

lemma dom_mul (hx : Steady l x) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᶠ i in l, ∀ s t, dist (y i s) (y i t) ≤ K * dist (x i s) (x i t)) :
    Steady l y where
  diam := by
    obtain ⟨C,hx⟩ := hx.diam
    refine ⟨K*C, ?_⟩
    filter_upwards [hx,h] with i hx h s t
    exact (h s t).trans (mul_le_mul_of_nonneg_left (hx s t) hK)
  equi s ε he := by
    obtain ⟨_,a,b⟩ := hx.equi s (ε / (K+1)) (by positivity)
    refine ⟨_, a, ?_⟩
    filter_upwards [b,h] with i b h t ht
    refine (h _ _).trans (le_trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg) ?_)
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (b _ ht)

lemma dom (hx : Steady l x)
    (h : ∀ᶠ i in l, ∀ s t, dist (y i s) (y i t) ≤ dist (x i s) (x i t)) :
    Steady l y :=
  hx.dom_mul zero_le_one (by simpa only [one_mul] using h)

lemma map (hx : Steady l x) {K} {f : ∀ i, X i → Y i}
    (h : ∀ i, LipschitzWith K (f i)) : Steady l (fun i s ↦ f i (x i s)) :=
  hx.dom_mul K.2 (Eventually.of_forall fun i _ _ ↦ (h i).dist_le_mul ..)

lemma const (p : ∀ i, X i) : Steady l (fun i (_ : Ω) ↦ p i) where
  diam := ⟨0, Eventually.of_forall fun i _ _ ↦ le_of_eq (dist_self _)⟩
  equi _ _ h := ⟨_, univ_mem, Eventually.of_forall fun i _ _ ↦ by simpa using h.le⟩

variable {Z : Type*} [PseudoMetricSpace Z] {z : Ω → Z}

lemma fixed (c : Continuous z) (b : HasBound z) : Steady l (fun _ ↦ z) where
  diam := by
    obtain ⟨C,h⟩ := Metric.isBounded_iff.mp b
    exact ⟨C, Eventually.of_forall fun _ _ _ ↦ h (Set.mem_range_self _) (Set.mem_range_self _)⟩
  equi s _ h :=
    ⟨_, Metric.tendsto_nhds.mp (c.tendsto s) _ h, Eventually.of_forall fun _ _ ht ↦ le_of_lt ht⟩

lemma limit (hx : Steady l x)
    (d : ∀ s t M, (∀ᶠ i in l, dist (x i s) (x i t) ≤ M) → dist (z s) (z t) ≤ M) :
    Continuous z ∧ HasBound z := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro s
    apply Metric.tendsto_nhds.mpr
    intro ε h
    obtain ⟨_,a,b⟩ := hx.equi s _ (half_pos h)
    filter_upwards [a] with t ht
    exact lt_of_le_of_lt (d t s _ (b.mono fun _ h ↦ h t ht)) (half_lt_self h)
  · obtain ⟨C,h⟩ := hx.diam
    exact Metric.isBounded_iff.mpr
      ⟨C, by rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩; exact d s t _ (h.mono fun _ h ↦ h s t)⟩

lemma finite [Finite Ω] [DiscreteTopology Ω]
    (d : ∀ s t, ∃ M, ∀ᶠ i in l, dist (x i s) (x i t) ≤ M) : Steady l x where
  diam := by
    choose m h using d
    obtain ⟨C,hC⟩ := (HasBound.of_finite (Function.uncurry m)).upper
    exact ⟨C, eventually_all.mpr fun s ↦ eventually_all.mpr fun t ↦
      (h s t).mono fun _ a ↦ a.trans (hC (s,t))⟩
  equi s _ h := ⟨{s}, by simp, Eventually.of_forall fun i ↦ by simpa using h.le⟩

lemma tendsto_mean (s : Ω) {f : I → Ω → ℝ} {g : Ω → ℝ} {μ : Mean Ω}
    (hf : Steady l f) (h : μ.Tight)
    (d : ∀ s, Tendsto (fun i ↦ f i s) l (𝓝 (g s))) :
    Tendsto (fun i ↦ μ (f i)) l (𝓝 (μ g)) := by
  refine h.tendsto hf.equi ?_ d
  obtain ⟨C,c⟩ := hf.diam
  refine ⟨C + (|g s|+1), ?_⟩
  filter_upwards [c, (d s).abs.eventually (ge_mem_nhds (lt_add_one _))] with i c e t
  simpa using (dist_triangle (f i t) (f i s) 0).trans
    (add_le_add (c t s) (by simpa using e : dist (f i s) 0 ≤ |g s| + 1))

end Steady
end OAI.NumberTheory.Langlands.Rack

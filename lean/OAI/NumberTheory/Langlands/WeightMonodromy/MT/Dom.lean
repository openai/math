module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated a.e. convergence in L²

For convenience bound every element (not just eventually).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Filter MeasureTheory Topology

structure Dom {I α : Type*} [MeasurableSpace α]
    (μ : Measure α) (l : Filter I) (f : I → α → ℝ) (p : α → ℝ) : Prop where
  meas (i) : AEMeasurable (f i) μ
  bound : ∃ g, MemLp g 2 μ ∧ ∀ i, ∀ᵐ x ∂μ, |f i x| ≤ g x
  ae : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (p x))

namespace Dom

variable {I J α : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter I}
    {f g : I → α → ℝ} {p q : α → ℝ}

lemma const (hp : MemLp p 2 μ) : Dom μ l (fun _ => p) p :=
  ⟨fun _ => hp.aemeasurable, ⟨_,hp.norm,fun _ => .of_forall fun _ => le_rfl⟩,
   .of_forall fun _ => tendsto_const_nhds⟩

lemma comp (h : Dom μ l f p) {a : J → I} {l'} (ha : Tendsto a l' l) :
    Dom μ l' (fun j => f (a j)) p := by
  obtain ⟨_,hm,hb⟩ := h.bound
  exact ⟨fun _ => h.meas _, ⟨_,hm,fun _ => hb _⟩,h.ae.mono fun _ hx => hx.comp ha⟩

lemma of_pair (h : Dom μ l f p) (k : Dom μ l g q)
    {j : I → α → ℝ} {r : α → ℝ}
    (hm : ∀ i, AEMeasurable (j i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, |j i x| ≤ |f i x| + |g i x|)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => j i x) l (𝓝 (r x))) :
    Dom μ l j r := by
  obtain ⟨_,mu,bu⟩ := h.bound
  obtain ⟨_,mv,bv⟩ := k.bound
  refine ⟨hm, ⟨_,mu.add mv, fun i => ?_⟩, ht⟩
  filter_upwards [bu i, bv i, hb i] with x hx hy hj
  exact hj.trans (add_le_add hx hy)

lemma inf (h : Dom μ l f p) (k : Dom μ l g q) :
    Dom μ l (fun i => f i ⊓ g i) (p ⊓ q) := by
  refine h.of_pair k (fun i => (h.meas i).min (k.meas i)) (fun i => .of_forall fun x => ?_)
    ((h.ae.and k.ae).mono fun _ hx => hx.1.min hx.2)
  rcases le_total (f i x) (g i x) with e|e <;> simp [e]

lemma sup (h : Dom μ l f p) (k : Dom μ l g q) :
    Dom μ l (fun i => f i ⊔ g i) (p ⊔ q) := by
  refine h.of_pair k (fun i => (h.meas i).max (k.meas i)) (fun i => .of_forall fun x => ?_)
    ((h.ae.and k.ae).mono fun _ hx => hx.1.max hx.2)
  rcases le_total (f i x) (g i x) with e|e <;> simp [e]

lemma sub (h : Dom μ l f p) (k : Dom μ l g q) :
    Dom μ l (fun i => f i - g i) (p - q) :=
  h.of_pair k (fun i => (h.meas i).sub (k.meas i)) (fun _ => .of_forall fun _ => abs_sub _ _)
    ((h.ae.and k.ae).mono fun _ hx => hx.1.sub hx.2)

variable [l.IsCountablyGenerated]

lemma integral_sq (h : Dom μ l f p) :
    Tendsto (fun i => ∫ x, f i x ^ 2 ∂μ) l (𝓝 (∫ x, p x ^ 2 ∂μ)) := by
  obtain ⟨b,hb,hb'⟩ := h.bound
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun i => ((h.meas i).pow_const 2).aestronglyMeasurable)
    (.of_forall fun i => ?_) hb.integrable_sq (h.ae.mono fun _ hx => hx.pow 2)
  filter_upwards [hb' i] with x hx
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hx _

lemma cost (h : Dom μ l f p) (k : Dom μ l g q) (w : ℝ) :
    Tendsto (fun i => w * ∫ x, (f i x - g i x)^2 ∂μ) l (𝓝 (w * ∫ x, (p x - q x)^2 ∂μ)) :=
  (h.sub k).integral_sq.const_mul w

lemma gap (h : Dom μ l f p) (hp : MemLp p 2 μ) :
    Tendsto (fun i => ∫ x, (f i x - p x)^2 ∂μ) l (𝓝 0) := by
  simpa using h.cost (const hp) 1

lemma exists_limit {X : Type*} [MetricSpace X] {x : ℕ → X}
    {f : ℕ → α → ℝ} (h : Dom μ atTop f p)
    {w : ℝ} (hd : ∀ i j, dist (x i) (x j) ^ 2 = w * ∫ t, (f i t - f j t)^2 ∂μ)
    {s} (hs : IsComplete s) (hx : ∀ i, x i ∈ s) :
    ∃ a ∈ s, Tendsto x atTop (𝓝 a) := by
  have hc : CauchySeq x := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have ht := (h.comp tendsto_fst).cost (h.comp tendsto_snd) w
    simp_rw [← hd] at ht
    simpa [Real.sqrt_sq dist_nonneg] using ht.sqrt
  exact hs _ hc (le_principal_iff.mpr (mem_map.mpr (univ_mem' hx)))

end Dom

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

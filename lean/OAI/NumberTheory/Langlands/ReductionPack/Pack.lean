module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Integral

/-!
# An elementary packing argument for volume estimates

Instead of constructing fundamental domains or explicitly unfolding, we
bound integrals on a covering space in terms of periodizations. This file
records some operations on such bounds, used for reduction theory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ReductionPack

open MeasureTheory Filter Topology
open scoped ENNReal


variable {X Y Γ Δ : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- A bound on the integral by the weighted sup of the periodization,
sampled on S. -/
def Pack (μ : Measure X) (τ : Γ → X → X) (S : Set X) (w : X → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : X → ℝ≥0∞), Measurable f → ∀ (a : ℝ≥0∞),
    (∀ x ∈ S, ∑' γ, f (τ γ x) ≤ w x * a) → ∫⁻ x, f x ∂μ ≤ C * a

namespace Pack

variable {μ : Measure X} {ν : Measure Y}
  {τ : Γ → X → X} {σ : Δ → Y → Y}
  {S : Set X} {T : Set Y} {w : X → ℝ≥0∞} {v : Y → ℝ≥0∞}

lemma skew [Countable Γ] [SFinite μ] [SFinite ν]
    (hx : Pack μ τ S w) (hy : Pack ν σ T v)
    {s : Γ → Y → Y} (hs : ∀ γ, MeasurePreserving (s γ) ν ν) :
    Pack (μ.prod ν) (fun (p : Γ × Δ) z => (τ p.1 z.1, s p.1 (σ p.2 z.2)))
      (S ×ˢ T) (fun z => w z.1 * v z.2) := by
  obtain ⟨B, hB, hx⟩ := hx
  obtain ⟨C, hC, hy⟩ := hy
  refine ⟨B * C, ENNReal.mul_ne_top hB hC, fun f hf a h => ?_⟩
  rw [lintegral_prod f hf.aemeasurable, mul_assoc]
  apply hx _ hf.lintegral_prod_right'
  intro x hxS
  let g γ y := f (τ γ x, s γ y)
  have hg γ : Measurable (g γ) :=
    hf.comp (measurable_const.prodMk (hs γ).measurable)
  have he γ : ∫⁻ y, g γ y ∂ν = ∫⁻ y, f (τ γ x, y) ∂ν :=
    (hs γ).lintegral_comp (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [← he]
  rw [← lintegral_tsum (fun γ => (hg γ).aemeasurable), mul_left_comm]
  apply hy _ (Measurable.tsum hg)
  intro y hyT
  rw [ENNReal.tsum_comm, mul_left_comm, ← mul_assoc]
  simpa [g, ENNReal.tsum_prod'] using h (x, y) ⟨hxS, hyT⟩

lemma prod [Countable Γ] [SFinite μ] [SFinite ν]
    (hx : Pack μ τ S w) (hy : Pack ν σ T v) :
    Pack (μ.prod ν) (fun (p : Γ × Δ) z => (τ p.1 z.1, σ p.2 z.2))
      (S ×ˢ T) (fun z => w z.1 * v z.2) :=
  hx.skew hy (fun _ => MeasurePreserving.id _)

section Group

variable [Countable Γ] [Group Γ]
  (hm : ∀ γ, MeasurePreserving (τ γ) μ μ)
  (ho : ∀ x, τ 1 x = x)
  (ha : ∀ γ γ' x, τ (γ * γ') x = τ γ (τ γ' x))
  {A : Set X} (hA : MeasurableSet A)
  (hc : ∀ x, ∃ γ, τ γ x ∈ A)
include hm ho ha hA hc

/-- Redistribute f onto A, preserving periodization and integral. -/
lemma rebalance {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∃ g : X → ℝ≥0∞, Measurable g ∧ Function.support g ⊆ A ∧
      (∫⁻ x, g x ∂μ) = ∫⁻ x, f x ∂μ ∧
      ∀ x, (∑' γ, g (τ γ x)) = ∑' γ, f (τ γ x) := by
  obtain ⟨p, hp⟩ := exists_surjective_nat Γ
  let s i := τ (p i) ⁻¹' A
  let f' i := (disjointed s i).indicator f
  have hme i : Measurable (f' i) :=
    hf.indicator (MeasurableSet.disjointed (fun j => hA.preimage (hm (p j)).measurable) i)
  have he x : ∑' i, f' i x = f x := by
    have hx : x ∈ ⋃ i, disjointed s i := by
      rw [iUnion_disjointed]
      obtain ⟨γ, hγ⟩ := hc x
      obtain ⟨i, rfl⟩ := hp γ
      exact Set.mem_iUnion.mpr ⟨i, hγ⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [tsum_eq_single i]
    · exact Set.indicator_of_mem hi _
    · exact fun _ h => Set.indicator_of_notMem
        (Set.disjoint_left.mp (disjoint_disjointed s (Ne.symm h)) hi) _
  let g i x := f' i (τ (p i)⁻¹ x)
  have hg i : Measurable (g i) := (hme i).comp (hm _).measurable
  refine ⟨fun x => ∑' i, g i x, Measurable.tsum hg, ?_, ?_, fun x => ?_⟩
  · intro x hx
    by_contra h
    apply hx
    have hz i : g i x = 0 := Set.indicator_of_notMem (by
      intro hy
      have : τ (p i) (τ (p i)⁻¹ x) ∈ A := disjointed_subset s i hy
      apply h
      rwa [← ha, mul_inv_cancel, ho] at this) _
    simp only [hz, tsum_zero]
  · rw [lintegral_tsum (fun i => (hg i).aemeasurable)]
    calc
      _ = ∑' i, ∫⁻ x, f' i x ∂μ := tsum_congr fun i => (hm _).lintegral_comp (hme i)
      _ = _ := by rw [← lintegral_tsum (fun i => (hme i).aemeasurable)]; simp_rw [he]
  · rw [ENNReal.tsum_comm]
    calc
      _ = ∑' i, ∑' γ, f' i (τ γ x) := tsum_congr fun i => by
        simp_rw [g, ← ha]
        exact (Equiv.mulLeft (p i)⁻¹).tsum_eq (fun γ => f' i (τ γ x))
      _ = _ := by rw [ENNReal.tsum_comm]; simp_rw [he]

/-- Sufficient to bound functions supported in A. -/
lemma reduce (h : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ (f : X → ℝ≥0∞), Measurable f → Function.support f ⊆ A → ∀ a,
      (∀ x ∈ S, ∑' γ, f (τ γ x) ≤ w x * a) →
        ∫⁻ x, f x ∂μ ≤ C * a) :
    Pack μ τ S w := by
  obtain ⟨C, hC, H⟩ := h
  refine ⟨C, hC, fun f hf a ha' => ?_⟩
  obtain ⟨g, hg, hgA, he, hp⟩ := rebalance hm ho ha hA hc hf
  rw [← he]
  exact H g hg hgA a (fun x hx => (hp x).trans_le (ha' x hx))

lemma of_cover (hs : A ⊆ S) (hw : Measurable w) (hi : ∫⁻ x in A, w x ∂μ ≠ ∞) :
    Pack μ τ S w := by
  apply reduce hm ho ha hA hc
  refine ⟨_, hi, fun f _ hs' a h => ?_⟩
  rw [← setLIntegral_eq_of_support_subset hs', ← lintegral_mul_const _ hw]
  refine lintegral_mono_ae ((ae_restrict_mem hA).mono fun x hx => ?_)
  calc
    f x ≤ ∑' γ, f (τ γ x) := (congr_arg f (ho x)).symm.trans_le
      (ENNReal.le_tsum 1 (f := fun γ => f (τ γ x)))
    _ ≤ w x * a := h x (hs hx)

/-- Estimate using surjective coordinates with periods that lift injectively.
The target Haar integral is a positive average of weighted source integrals.
After moving onto A one only has to control weights at selected points of T,
namely where the lifted orbit can meet A.
-/
lemma transfer {K : Type} [MeasurableSpace K] (dk : Measure K) [IsFiniteMeasure dk]
    (hy : Pack ν σ T v) (p : K → Y → X) (hp : ∀ k, Measurable (p k))
    (i : Δ → Γ) (hi : Function.Injective i)
    (he : ∀ k b y, p k (σ b y) = τ (i b) (p k y))
    {d : Y → ℝ≥0∞} (hd : Measurable d) (hd' : ∀ b y, d (σ b y) = d y)
    {c : ℝ≥0∞} (hc' : c ≠ ∞)
    (hint : ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂μ) = c * ∫⁻ k, ∫⁻ y, d y * f (p k y) ∂ν ∂dk)
    (hw : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ k, ∀ y ∈ T, (∃ b, p k (σ b y) ∈ A) →
      p k y ∈ S ∧ d y * w (p k y) ≤ v y * B) :
    Pack μ τ S w := by
  apply reduce hm ho ha hA hc
  obtain ⟨B, hB, hw⟩ := hw
  obtain ⟨C, hC, h⟩ := hy
  refine ⟨c * (C * B * dk Set.univ), by finiteness, fun f hf hs a hb => ?_⟩
  have hkey k : ∫⁻ y, d y * f (p k y) ∂ν ≤ C * (B * a) := by
    apply h _ (hd.mul (hf.comp (hp k)))
    intro y hy
    change ∑' b, d (σ b y) * f (p k (σ b y)) ≤ _
    by_cases heA : ∃ b, p k (σ b y) ∈ A
    · obtain ⟨hx, hv⟩ := hw k y hy heA
      simp_rw [hd', he]
      rw [ENNReal.tsum_mul_left]
      calc
        _ ≤ d y * (w (p k y) * a) :=
          mul_le_mul' le_rfl ((ENNReal.tsum_comp_le_tsum_of_injective hi
            (fun γ => f (τ γ (p k y)))).trans (hb _ hx))
        _ ≤ _ := by rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul' hv le_rfl
    · have hz b : f (p k (σ b y)) = 0 := by
        by_contra hne
        exact heA ⟨b, hs hne⟩
      simp [hz]
  rw [hint f hf]
  refine (mul_le_mul' le_rfl (lintegral_mono hkey)).trans ?_
  rw [lintegral_const]
  exact le_of_eq (by ac_rfl)

end Group

end Pack
end OAI.NumberTheory.Langlands.ReductionPack

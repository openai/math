module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

namespace OAI

/-!
# Equivariant extension from an orbit

A prescribed value at a point in a finite dimensional representation of
a compact group can be smoothly and equivariantly extended, provided the
stabilizer fixes it. Moreover the extension can be compactly supported
and can vanish on a specified closed invariant set missing the point.

We do not need Lie group theory here. We average with Haar measure and
argue by duality.
-/

namespace Yamabe.Continuation.ResolventProbe

open MeasureTheory Filter Set
open scoped Topology ContDiff

variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma contDiff_integral_compact [FiniteDimensional ℝ W]
    {G A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ]
    {c : G → A} (hc : Continuous c) {F : V × A → W} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => ∫ g, F (x, c g) ∂μ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing W with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun x g => F (x, c g))
        (h.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))) isCompact_univ)
  | succ n ih =>
    let D : V × A → V →L[ℝ] W := fun p => fderiv ℝ (fun x => F (x, p.2)) p.1
    have hD : ContDiff ℝ ∞ D :=
      ContDiff.fderiv (f := fun p x => F (x, p.2))
        (h.comp (contDiff_snd.prodMk (contDiff_fst.snd))) contDiff_fst (by simp)
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨_, ih hD, fun x => ?_⟩
    obtain ⟨C, hC⟩ :=
      ((isCompact_closedBall x 1).prod (isCompact_range hc)).exists_bound_of_continuousOn
        hD.continuous.continuousOn
    have iF (y) : Integrable (fun g => F (y, c g)) μ :=
      (h.continuous.comp (continuous_const.prodMk hc)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have iD : Integrable (fun g => D (x, c g)) μ :=
      (hD.continuous.comp (continuous_const.prodMk hc)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun y g => D (y, c g)) (Metric.closedBall_mem_nhds x zero_lt_one)
      (.of_forall fun y => (iF y).aestronglyMeasurable) (iF x) (iD.aestronglyMeasurable)
      (.of_forall fun g y hy => hC _ ⟨hy, mem_range_self g⟩) (integrable_const C)
    refine .of_forall fun g y _ => ?_
    have : ContDiff ℝ ∞ (fun x => F (x, c g)) := h.comp (contDiff_id.prodMk contDiff_const)
    exact (this.differentiable (by simp) y).hasFDerivAt

variable {G : Type} [Group G]
  (ρ : G →* (V ≃L[ℝ] V)) (σ : G →* (W ≃L[ℝ] W))

private def values (s : Set V) (x : V) : Submodule ℝ W where
  carrier := {w | ∃ f : V → W, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∀ g v, f (ρ g v) = σ g (f v)) ∧ (∀ v ∈ s, f v = 0) ∧ f x = w}
  zero_mem' := ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero,
    fun _ _ => (map_zero _).symm, fun _ _ => rfl, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, kf, ef, sf, rfl⟩ ⟨g, hg, kg, eg, sg, rfl⟩
    exact ⟨_, hf.add hg, kf.add kg, fun t v => by simp [ef, eg],
      fun v h => by simp [sf v h, sg v h], rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, kf, ef, sf, rfl⟩
    exact ⟨_, contDiff_const.smul hf, kf.smul_left, fun t v => by simp [ef],
      fun v h => by simp [sf v h], rfl⟩

variable [FiniteDimensional ℝ W] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (hρ : Continuous fun g => (ρ g : V →L[ℝ] V)) (hσ : Continuous fun g => (σ g : W →L[ℝ] W))

include hρ hσ

private lemma average_mem [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {s : Set V} (hs : ∀ g, MapsTo (ρ g) s s)
    {f : V → W} (hf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f)
    (sf : ∀ v ∈ s, f v = 0) (x : V) :
    (∫ g, σ g (f (ρ g⁻¹ x)) ∂μ) ∈ values ρ σ s x := by
  refine ⟨fun v => ∫ g, σ g (f (ρ g⁻¹ v)) ∂μ, ?_, ?_, ?_, ?_, rfl⟩
  · exact contDiff_integral_compact μ (hσ.prodMk (hρ.comp continuous_inv))
      (F := fun p => p.2.1 (f (p.2.2 p.1)))
      (contDiff_snd.fst.clm_apply (hf.comp (contDiff_snd.snd.clm_apply contDiff_fst)))
  · have K : IsCompact ((fun p => ρ p.1 p.2) '' (univ ×ˢ tsupport f)) :=
      (isCompact_univ.prod kf).image ((hρ.comp continuous_fst).clm_apply continuous_snd)
    refine .of_support_subset_isCompact K fun v hv => ?_
    by_contra h
    have he (g) : f (ρ g⁻¹ v) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' =>
        h ⟨(g, ρ g⁻¹ v), ⟨mem_univ _, h'⟩, by simp only [map_inv]; exact (ρ g).apply_symm_apply v⟩
    exact hv (by simp only [he, map_zero, integral_zero])
  · intro g v
    dsimp
    rw [← integral_mul_left_eq_self _ g, ← (σ g).integral_comp_comm]
    have h (z) : ρ (g * z)⁻¹ (ρ g v) = ρ z⁻¹ v := by
      change (ρ (g * z)⁻¹ * ρ g) v = _
      rw [← map_mul, mul_inv_rev, inv_mul_cancel_right]
    simp only [h, map_mul]
    rfl
  · intro v hv
    have he (g) : f (ρ g⁻¹ v) = 0 := sf _ (hs _ hv)
    simp only [he, map_zero, integral_zero]

private lemma values_pos {s : Set V} (hs : IsClosed s) (hstable : ∀ g, MapsTo (ρ g) s s)
    {x : V} (hx : x ∉ s) {w : W} (hw : ∀ g, ρ g x = x → σ g w = w)
    (L : W →L[ℝ] ℝ) (hL : 0 < L w) :
    ∃ y ∈ values ρ σ s x, 0 < L y := by
  borelize G
  let p := fun g => ρ g⁻¹ x
  have hp : Continuous p := (hρ.comp continuous_inv).clm_apply continuous_const
  -- L(σ(g)w) stays positive when p(g) is close to x.
  let bad := p '' {g | L (σ g w) ≤ 0}
  have K : IsClosed bad :=
    ((isClosed_le (L.continuous.comp (hσ.clm_apply continuous_const))
      continuous_const).isCompact.image hp).isClosed
  have n : x ∉ bad := by
    rintro ⟨g, hg : L (σ g w) ≤ 0, he⟩
    have he' := hw g (calc
      ρ g x = ρ g (p g) := by rw [he]
      _ = x := by simp only [p, map_inv]; exact (ρ g).apply_symm_apply x)
    rw [he'] at hg
    exact hL.not_ge hg
  -- Average a bump avoiding bad ∪ s.
  obtain ⟨b, hb, kb, db, rb, bx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (inter_mem (hs.isOpen_compl.mem_nhds hx) (K.isOpen_compl.mem_nhds n))
  have vb (v) (hv : v ∈ s) : b v = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (hb h).1 hv
  let I := fun g => σ g (b (p g) • w)
  refine ⟨∫ g, I g ∂Measure.haar, average_mem ρ σ hρ hσ Measure.haar hstable
    (db.smul contDiff_const) kb.smul_right (fun v hv => by simp [vb v hv]) _, ?_⟩
  have hI : Continuous I :=
    hσ.clm_apply ((db.continuous.comp hp).smul continuous_const)
  rw [← L.integral_comp_comm (hI.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hLI : Continuous fun g => L (I g) := L.continuous.comp hI
  apply hLI.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _) _ (x := 1)
  · simp only [I, p, inv_one, map_one]
    change L (b x • w) ≠ 0
    rw [bx, one_smul]
    exact hL.ne'
  · intro g
    change 0 ≤ L (σ g (b (p g) • w))
    rw [map_smul, map_smul, smul_eq_mul]
    by_cases h : b (p g) = 0
    · rw [h, zero_mul]
    have nbad : p g ∉ bad := (hb (subset_tsupport _ h)).2
    exact mul_nonneg (rb (mem_range_self _)).1 (le_of_not_ge fun hg => nbad ⟨g, hg, rfl⟩)

/-- Smooth equivariant extension from an orbit, avoiding `s`. -/
public theorem exists_smooth_equivariant
    {s : Set V} (hs : IsClosed s) (hstable : ∀ g, MapsTo (ρ g) s s)
    {x : V} (hx : x ∉ s) {w : W} (hw : ∀ g, ρ g x = x → σ g w = w) :
    ∃ f : V → W, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ g v, f (ρ g v) = σ g (f v)) ∧ (∀ v ∈ s, f v = 0) ∧ f x = w := by
  change w ∈ values ρ σ s x
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := values ρ σ s x),
    Submodule.mem_dualCoannihilator]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  by_contra h
  let L := LinearMap.toContinuousLinearMap φ
  rcases lt_or_gt_of_ne h with hl|hr
  · obtain ⟨y, hy, pos⟩ := values_pos ρ σ hρ hσ hs hstable hx hw (-L) (neg_pos.mpr hl)
    exact pos.ne' (neg_eq_zero.mpr (hφ y hy))
  · obtain ⟨y, hy, pos⟩ := values_pos ρ σ hρ hσ hs hstable hx hw L hr
    exact pos.ne' (hφ y hy)

end Yamabe.Continuation.ResolventProbe

end OAI

module

public import OAI.NumberTheory.Transcendence.Shared.Laplacian
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Laplacian of a weighted integral

Adapted from OAI.NumberTheory.Transcendence.Shared.TensorPoly param_lap and helpers. Here
the domain of integration is compact in ℂ and we have an integrable weight.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

open scoped Laplacian

namespace Lens

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s K : Set ℂ} (hs : IsOpen s) (hk : IsCompact K) {w : ℂ → ℝ} (hw : IntegrableOn w K)

private def read (K : Set ℂ) (w : ℂ → ℝ) (f : ℂ × ℂ → F) (z : ℂ) :=
  ∫ t in K, w t • f (z,t)

private def D (f : ℂ × ℂ → F) (p : ℂ × ℂ) :=
  fderiv ℝ (fun z => f (z,p.2)) p.1

variable {f : ℂ × ℂ → F}

private theorem smoothD {p} {n : WithTop ℕ∞} (h : ContDiffAt ℝ (n+1) f p) :
    ContDiffAt ℝ n (D f) p :=
  ContDiffAt.fderiv (f := fun x : ℂ × ℂ => fun z => f (z,x.2))
    (h.comp (p,p.1) (f := fun x : (ℂ × ℂ) × ℂ => (x.2,x.1.2)) (by fun_prop))
    contDiffAt_fst le_rfl

include hk hw

private theorem int (h : ContinuousOn f (s ×ˢ K)) {z} (hz : z ∈ s) :
    IntegrableOn (fun t => w t • f (z,t)) K :=
  hw.smul_continuousOn (h.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ h => ⟨hz,h⟩)) hk

private theorem dom (h : ContinuousOn f (s ×ˢ K)) {U} (hu : IsCompact U) (hus : U ⊆ s) :
    ∃ b : ℂ → ℝ, IntegrableOn b K ∧ ∀ᵐ t ∂volume.restrict K, ∀ z ∈ U, ‖w t • f (z,t)‖ ≤ b t := by
  obtain ⟨c,hc⟩ := (hu.prod hk).exists_bound_of_continuousOn (h.mono (prod_mono hus .rfl))
  exact ⟨_,(Integrable.norm hw).mul_const c, (ae_restrict_mem hk.measurableSet).mono
    fun t ht z hz => by rw [norm_smul]; gcongr; exact hc _ ⟨hz,ht⟩⟩

include hs

private theorem cont (h : ∀ p ∈ s ×ˢ K, ContinuousAt f p) :
    ContinuousOn (read K w f) s := by
  intro z hz
  obtain ⟨U,hu,hz',hus⟩ := exists_compact_subset hs hz
  have hc : ContinuousOn f (s ×ˢ K) := fun _ hp => (h _ hp).continuousWithinAt
  obtain ⟨b,hb,hbd⟩ := dom hk hw hc hu hus
  exact (continuousAt_of_dominated
    ((hs.eventually_mem hz).mono fun _ hy => (int hk hw hc hy).aestronglyMeasurable)
    (eventually_of_mem (mem_interior_iff_mem_nhds.mp hz') fun y hy =>
      hbd.mono fun _ hh => hh y hy) hb
    ((ae_restrict_mem hk.measurableSet).mono fun _ ht =>
      continuousAt_const.smul ((h _ ⟨hz,ht⟩).comp (continuousAt_id.prodMk_nhds
        continuousAt_const)))).continuousWithinAt

private theorem diff (h : ∀ p ∈ s ×ˢ K, ContDiffAt ℝ 1 f p) {z} (hz : z ∈ s) :
    HasFDerivAt (read K w f) (read K w (D f) z) z := by
  obtain ⟨U,hu,hz',hus⟩ := exists_compact_subset hs hz
  have hc : ContinuousOn f (s ×ˢ K) := fun _ hp => (h _ hp).continuousAt.continuousWithinAt
  have hd : ContinuousOn (D f) (s ×ˢ K) := fun _ hp =>
    (smoothD (n := 0) (h _ hp)).continuousAt.continuousWithinAt
  obtain ⟨b,hb,hbd⟩ := dom hk hw hd hu hus
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z t => w t • D f (z,t)) (mem_interior_iff_mem_nhds.mp hz')
    ((hs.eventually_mem hz).mono fun _ hy => (int hk hw hc hy).aestronglyMeasurable)
    (int hk hw hc hz) (int hk hw hd hz).aestronglyMeasurable hbd hb
    ((ae_restrict_mem hk.measurableSet).mono fun t ht y hy =>
      (((h _ ⟨hus hy, ht⟩).comp y (f := fun x => (x,t)) (by fun_prop)).differentiableAt
        one_ne_zero).hasFDerivAt.const_smul _)

variable [CompleteSpace F]

open ContinuousLinearMap in
lemma lap (h : ∀ p ∈ s ×ˢ K, ContDiffAt ℝ 2 f p) {z} (hz : z ∈ s) :
    ContDiffAt ℝ 2 (fun x => ∫ t in K, w t • f (x,t)) z ∧
    Δ (fun x => ∫ t in K, w t • f (x,t)) z = ∫ t in K, w t • Δ (fun x => f (x,t)) z := by
  have h₁ p hp := (h p hp).of_le (show 1 ≤ _ by simp)
  have hd p hp := smoothD (n := 1) (h p hp)
  have hd₂ p hp := (smoothD (n := 0) (hd p hp)).continuousAt
  constructor
  · change ContDiffAt ℝ 2 (read K w f) z
    apply ContDiffOn.contDiffAt _ (hs.mem_nhds hz)
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hs).mpr
      ⟨fun x hx => (diff hs hk hw h₁ hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ (fun _ hx => (diff hs hk hw h₁ hx).fderiv)
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hs).mpr
      ⟨fun x hx => (diff hs hk hw hd hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ (fun _ hx => (diff hs hk hw hd hx).fderiv)
    exact contDiffOn_zero.mpr (cont hs hk hw hd₂)
  · let e := Complex.orthonormalBasisOneI
    let L (i : Fin 2) := (apply ℝ F (e i)).comp (apply ℝ (ℂ →L[ℝ] F) (e i))
    have aux (g : ℂ → F) : Δ g z = (L 0 + L 1) (fderiv ℝ (fderiv ℝ g) z) := by
      rw [Lap.coord e, Fin.sum_univ_two]; rfl
    have eq t : Δ (fun x => f (x,t)) z = (L 0 + L 1) (D (D f) (z,t)) := aux _
    simp_rw [eq, ←map_smul]
    have he : fderiv ℝ (read K w f) =ᶠ[𝓝 z] read K w (D f) :=
      (hs.eventually_mem hz).mono fun _ hx => (diff hs hk hw h₁ hx).fderiv
    change Δ (read K w f) z = _
    rw [aux, he.fderiv_eq, (diff hs hk hw hd hz).fderiv]
    exact ((L 0 + L 1).integral_comp_comm (int hk hw
      (fun _ hp => (hd₂ _ hp).continuousWithinAt) hz)).symm

end Lens
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat

module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Optic
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank.Laws
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FrameOps
public import OAI.NumberTheory.Langlands.EN.Metric
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Shade
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ProfileDense
import OAI.NumberTheory.Langlands.BTMetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Angular collars on frames

Clipping a frame by an angular profile. Compatibility between the
ordinary and angular apartments, if verified at true taps, follows
at all profiles by lattice identities and continuity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square EN Filter MeasureTheory Topology

def collar (f : Image) (q : Profile) (x : Xi) := min (f x) (q x.1)

variable {m : Mode} {w b : ℝ} {f : Image} {q : Profile}

lemma collar_le : collar f q ≤ᵐ[rays] f := .of_forall fun _ => min_le_left ..

lemma Frame.collar (h : Frame f) (hq : Reg q) (hn : ∀ᵐ a ∂ω, 0 ≤ q a) :
    Frame (collar f q) :=
  h.of_le (h.meas.min
    (hq.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving qm_fst))
    ((h.nonneg.and (qm_fst.ae hn)).mono fun _ k => le_min k.1 k.2) collar_le

lemma Fits.collar (h : Fits m w b f) (hq : Reg q) (hn : ∀ᵐ a ∂ω, 0 ≤ q a) :
    Fits m w b (collar f q) :=
  h.of_le (h.toFrame.collar hq hn) collar_le

lemma tends_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (b : α → ℝ) (hb : Integrable (fun x => b x ^ 2) μ)
    {f : α → ℝ} (hf : AEMeasurable f μ)
    {g : ℕ → α → ℝ} (hg : ∀ n, AEMeasurable (g n) μ)
    (h : ∀ n, ∀ᵐ x ∂μ, g n x ∈ Set.Icc 0 (b x))
    (l : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, (g n x - f x)^2 ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero α ℝ (μ := μ)]
  apply tendsto_integral_of_dominated_convergence (fun x => b x ^ 2)
    (fun n => (((hg n).sub hf).pow_const 2).aestronglyMeasurable) hb
  · intro n
    filter_upwards [ae_all_iff.mpr h,l] with x hx hl
    rw [norm_pow,Real.norm_eq_abs]
    have fx := isClosed_Icc.mem_of_tendsto hl (.of_forall hx)
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_iff.mpr ⟨?_,?_⟩) _
    · exact (sub_le_self _ fx.1).trans (hx n).2
    · exact (sub_le_self _ (hx n).1).trans fx.2
  · filter_upwards [l] with x hx
    simpa using (hx.sub (tendsto_const_nhds (x := f x))).pow 2

lemma tends_window {X : Type*} [PseudoMetricSpace X] {x : X} {y : ℕ → X}
    {z : ℕ → ℝ} (l : Tendsto z atTop (𝓝 0))
    (c : ℝ) (h : ∀ n, dist (y n) x ^ 2 = c * z n) :
    Tendsto y atTop (𝓝 x) := by
  have a : Tendsto (fun n => dist (y n) x ^ 2) atTop (𝓝 0) := by
    simp_rw [h]; simpa using l.const_mul c
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Real.sqrt_sq dist_nonneg] using a.sqrt

lemma collar_all [EmMetricTheorem] (B : Bank) [B.OK] {A : AL}
    (W : Image → Em B.geo A) (k : ℝ)
    (tap : ∀ {f q}, Fits m w b f → IsTap q → (∀ᵐ a ∂ω, 0 ≤ q a) →
      W (collar f q) = W f ⊓ B.shade A q)
    (metric : ∀ {f g I}, Fits m w b f → Fits m w b g → Narrow w I →
      InBand f I → InBand g I → dist (W f) (W g) ^ 2 = k * ∫ x, (f x - g x)^2 ∂rays)
    (hf : Fits m w b f) (hq : Reg q) (hn : ∀ᵐ a ∂ω, 0 ≤ q a) :
    W (collar f q) = W f ⊓ B.shade A q := by
  have poly {f u} (hf : Fits m w b f) (hu : ShadePoly u) (h : ∀ᵐ a ∂ω, 0 ≤ u a) :
      W (collar f u) = W f ⊓ B.shade A u := by
    induction hu generalizing f with
    | tap ht => exact tap hf ht h
    | @inf p r hp hr ih jh =>
      have hp' : ∀ᵐ a ∂ω, 0 ≤ p a := h.mono fun _ i => le_trans i inf_le_left
      rw [show collar f (p ⊓ r) = collar (collar f p) r from funext fun _ => (min_assoc ..).symm,
        jh (hf.collar hp.reg hp') (h.mono fun _ i => le_trans i inf_le_right),
        ih hf hp',inf_assoc,B.shade_inf A hp.reg hr.reg]
  obtain ⟨c,-,hc⟩ := ae_le_of_memLp_top hq
  obtain ⟨u,hu,ub,ul⟩ := reg_approx hq ((hn.and hc).mono fun _ i =>
    ⟨i.1,(abs_le.mp i.2).2⟩)
  have un n : ∀ᵐ a ∂ω, 0 ≤ u n a := .of_forall fun _ => (ub _ _).1
  have l : Tendsto (fun n => B.shade A (u n)) atTop (𝓝 (B.shade A q)) :=
    tends_window (tends_L2 (fun _ => c) (integrable_const _) hq.aemeasurable
      (fun n => (hu n).reg.aemeasurable) (fun n => .of_forall (ub n)) ul) _
      fun n => B.dist_shade A (hu n).reg hq
  have := BTMetric.topologicalLattice (Em B.geo A)
  refine tendsto_nhds_unique ?_ (tendsto_const_nhds.inf_nhds l)
  simp_rw [← poly hf (hu _) (un _)]
  obtain ⟨_,hi,hb⟩ := hf.narrow
  have P n := hf.collar (hu n).reg (un n)
  have Q := hf.collar hq hn
  exact tends_window (tends_L2 f hf.integrable_sq Q.meas
    (fun n => (P n).meas) (fun n => (P n).nonneg.and collar_le)
    ((qm_fst.ae ul).mono fun _ i => tendsto_const_nhds.min i)) _
    fun n => metric (P n) Q hi (hb.weaken (P n).nonneg collar_le) (hb.weaken Q.nonneg collar_le)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT


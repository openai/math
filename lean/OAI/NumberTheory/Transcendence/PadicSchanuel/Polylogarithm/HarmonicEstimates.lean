module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Basic
-- Uses private lemmas (bill_psh etc.), to avoid duplicating those proofs.
import all OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Energy
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Subharmonic bounds for cutting disks

Sums of potentials give simultaneous cuts. A truncated negative logarithmic
norm controls avoidance of zeros. Potentials for the individual moments
control their excursions along a disk.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.HarmonicEstimates

open OAI.Analysis.Harmonic
open Metric Filter Topology Real OAI.NumberTheory.Transcendence.Schanuel DiskReturn

local notation "D" => closedBall (0 : ℂ) 1

/-- A nonnegative superharmonic potential with value at most `e` at the origin
enforces `P` on its sublevel set below one. -/
@[expose] public def HasCutPotential (e : ℝ) (P : ℂ → Prop) : Prop :=
  ∃ V : ℂ → ℝ, Subharmonic (-V) D ∧ (∀ z ∈ D, 0 ≤ V z) ∧ V 0 ≤ e ∧
    ∀ z ∈ D, V z < 1 → P z

public lemma HasCutPotential.mono {e e' : ℝ} {P} (h : HasCutPotential e P) (he : e ≤ e') : HasCutPotential e' P := by
  obtain ⟨V,ps,nn,c,g⟩ := h
  exact ⟨V, ps, nn, c.trans he, g⟩

public lemma exists_cut_forall {ι : Type*} [Fintype ι] {e : ℝ} {P : ι → ℂ → Prop}
    (h : ∀ i, HasCutPotential e (P i)) :
    HasCutPotential (Fintype.card ι * e) (fun z => ∀ i, P i z) := by
  choose V ps nn c g using h
  refine ⟨fun z => ∑ i, V i z, ?_, fun _ hz => Finset.sum_nonneg (fun i _ => nn i _ hz),
    ?_, ?_⟩
  · exact (Subharmonic.sum (u := Finset.univ) (fun i _ => ps i)).congr (by intro; simp)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => c i)
  · exact fun z hz h i => g i z hz ((Finset.single_le_sum (f := fun i => V i z)
      (fun j _ => nn j z hz) (Finset.mem_univ i)).trans_lt h)

variable {p : Bool → ℂ} {H B ε : ℝ} {x t : ℂ} {f : ℂ → ℂ}

public lemma HasCutPotential.cut {e : ℝ} {P} (h : HasCutPotential e P) (w : StoppingDisks) (he : e < 1)
    (hf : Returns p H B ε x t f) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g D ∧ g 0 = 0 ∧ Set.MapsTo g D D ∧
      (∀ z ∈ D, P (g z)) ∧ Returns p H B (ε + e) x t (f ∘ g) := by
  obtain ⟨V,ps,nn,c,good⟩ := h
  obtain ⟨g,hg,h0,hm,hb,hr⟩ := w.cut hf V
    (by simpa using ps.continuousOn.neg) nn (c.trans_lt he) (ps.mono fun _ hz => hz.1)
  have hm' := hm.mono_right ball_subset_closedBall
  exact ⟨g, hg, h0, hm', fun z hz => good _ (hm' hz) (hb z hz),
    hr.mono le_rfl (add_le_add le_rfl c)⟩

open MeasureTheory in
public lemma measure_bad_boundary_le (hf : Returns p H B ε x t f) :
    circleMeasure.real {z : Circle | exp (-4.25 * H) ≤ dist (f z) t} ≤ ε := by
  obtain ⟨q,nn,avg,hit⟩ := hf.hit
  have hi : Integrable q circleMeasure :=
    q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := (mul_meas_ge_le_integral_of_nonneg (.of_forall nn) hi 1).trans avg.le
  rw [one_mul] at h
  refine le_trans ?_ h
  exact measureReal_mono (fun z hz => le_of_not_gt fun hq => not_lt_of_ge hz (hit z hq))
    (measure_ne_top _ _)

lemma subharmonic_log_max {a : ℝ} (ha : 0 < a) {s : Set ℂ} (hf : AnalyticOnNhd ℂ f s) :
    Subharmonic (fun z => log (max a ‖f z‖)) s := by
  refine Subharmonic.of_support ((continuousOn_const.sup hf.continuousOn.norm).log
    (fun _ _ => (ha.trans_le (le_max_left ..)).ne')) ?_
  intro z hz
  rcases le_or_gt ‖f z‖ a with h | h
  · exact ⟨_, univ_mem, _, Subharmonic.const (log a), by rw [max_eq_left h],
      fun _ _ => log_le_log ha (le_max_left ..)⟩
  · refine ⟨{z ∈ s | a < ‖f z‖},
      inter_mem (mem_interior_iff_mem_nhds.mp hz)
        ((hf z (interior_subset hz)).continuousAt.norm.eventually (lt_mem_nhds h)),
      fun z => log ‖f z‖,
      Subharmonic.harmonicOnNhd fun y hy => (hf y hy.1).harmonicAt_log_norm
        (norm_pos_iff.mp (ha.trans hy.2)), ?_, ?_⟩
    · rw [max_eq_right h.le]
    · exact fun _ hy => log_le_log (ha.trans hy.2) (le_max_right ..)

lemma from_scale {J T : ℝ} (ht : 0 < T) (V : ℂ → ℝ) (ps : Subharmonic (-V) D)
    (nn : ∀ z ∈ D, 0 ≤ V z) (c : V 0 ≤ J)
    {P : ℂ → Prop} (g : ∀ z ∈ D, V z < T → P z) : HasCutPotential (J / T) P :=
  ⟨fun z => V z / T, (ps.nonneg_mul (inv_pos.mpr ht).le).congr
    (fun _ _ => by simp [div_eq_inv_mul]),
    fun z hz => div_nonneg (nn z hz) ht.le,
    div_le_div_of_nonneg_right c ht.le, fun z hz h => g z hz ((div_lt_one ht).mp h)⟩

variable {J T : ℝ}

/-- Bound the function away from zero on the cut disk. -/
public lemma cut_away_from_zeros (hj : 0 ≤ J) (ht : 0 < T) (hf : AnalyticOnNhd ℂ f D)
    (hl : exp (-J) ≤ ‖f 0‖) (hu : ∀ z ∈ D, ‖f z‖ ≤ exp J) :
    HasCutPotential (2*J / T) (fun z => exp (-T) ≤ ‖f z‖) := by
  let m z := max (exp (-T)) ‖f z‖
  have hp (z) : 0 < m z := (exp_pos _).trans_le (le_max_left ..)
  refine from_scale ht (fun z => J - log (m z)) ?_ ?_ ?_ ?_
  · exact ((subharmonic_log_max (exp_pos (-T)) hf).add_const (-J)).congr
      (fun _ _ => by simp [m, sub_eq_add_neg, add_comm])
  · exact fun z hz => sub_nonneg.mpr ((log_le_iff_le_exp (hp z)).mpr
      (max_le (exp_le_exp.mpr ((neg_nonpos.mpr ht.le).trans hj)) (hu z hz)))
  · linarith only [(le_log_iff_exp_le (hp 0)).mpr (hl.trans (le_max_right ..))]
  · intro z _ h
    by_contra! hx
    rw [show m z = _ from max_eq_left hx.le, log_exp] at h
    linarith only [h, hj]

/-- Bound the norm of a primitive by comparing its derivative to another function. -/
public lemma cut_norm_le_of_deriv_le {d M : ℝ} (hd : 0 < d) (ht : 0 < T) (hm : 0 < M)
    {L : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (hl : AnalyticOnNhd ℂ L D)
    (hf₀ : ‖f 0‖ ≤ d*T) (hlb : ∀ z ∈ D, |(L z).re| ≤ T)
    (hb : ∀ z ∈ D, ‖deriv f z‖ ≤ d * ‖deriv L z‖) :
    HasCutPotential (6*(d*T)^2 / M^2) (fun z => ‖f z‖ ≤ M) := by
  let c := (d*T)^2
  have hc : 0 < c := by unfold c; positivity
  let g z := L z / T
  have hg (z) (hz : z ∈ D) : |(g z).re| ≤ 1 := by
    unfold g
    rw [Complex.div_ofReal_re, abs_div, abs_of_pos ht, div_le_one ht]
    exact hlb z hz
  let V z := bill c (f z) (g z) 0 z
  have low (z) (hz : z ∈ D) : ‖f z‖^2 ≤ V z :=
    bill_below hc.le (hg z hz) (by simp) hz _
  refine from_scale (pow_pos hm 2) V ?_ (fun z hz => (sq_nonneg _).trans (low z hz)) ?_
    (fun z hz h => le_of_sq_le_sq ((low z hz).trans h.le) hm.le)
  · refine bill_psh hc hf (L := g) (R := fun _ => 0)
      (fun z hz => (hl z hz).div_const) analyticOnNhd_const ?_
    intro z hz
    apply (pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2).trans_eq
    unfold c g
    rw [((hl z hz).differentiableAt.hasDerivAt.div_const _).deriv, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    simp only [deriv_const', norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, ← mul_pow, mul_assoc, mul_div_cancel₀ _ ht.ne']
  · calc
      V 0 = ‖f 0‖^2 + bill c 0 (g 0) 0 0 := by simp [V, bill]
      _ ≤ (d*T)^2 + c * 5 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf₀ _) (bill_above hc.le ..)
      _ = _ := by unfold c; ring

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.HarmonicEstimates

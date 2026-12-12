module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Short
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Norm

/-! # Raw short-patch estimates, *Arithmetic estimates* H.4/K.3 — proof -/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open OAI.NumberTheory.Transcendence.Schanuel.Meromorphic (Disk)
open Real (exp log)
open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Patch

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq V]
  {L a B H : ℝ} {δ : ℂ} {f : ℂ → Matrix U V ℂ} {g : ℂ → Matrix V U ℂ}

lemma big (h : 0 < L) : 4 * L ≤ exp (L + 4) := by
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp L, Real.add_one_le_exp 4]

lemma smallDisk (hL : 0 < L) (ha : L⁻¹ ≤ a) (hδ : ‖δ‖ ≤ a/4)
    (hB : 0 < B) (hf : ∀ z, ‖z‖ ≤ a/2 → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ B) :
    Disk 0 (L+4) (log B) (fun w => f (w - δ)) := by
  intro w hw
  rw [dist_zero_right, Real.exp_neg] at hw
  replace hw := hw.trans (inv_anti₀ (by positivity) (big hL))
  rw [mul_inv_rev] at hw
  obtain ⟨han, hb⟩ := hf (w - δ) ((norm_sub_le ..).trans (by linarith))
  rw [Real.exp_log hB]
  exact ⟨han.comp (f := fun w => w - δ) (analyticAt_id.sub analyticAt_const), hb⟩

lemma extract (hL : 0 < L) (ha : L⁻¹ ≤ a) (hδ : ‖δ‖ ≤ a/4)
    (hB : 0 < B) (hf : ∀ z, ‖z‖ ≤ a/2 → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ B)
    (d : ℕ) :
    ‖peel d (fun w => f (w - δ))‖ ≤ B * exp (d * (1 + (L + 4))) := by
  simpa only [Real.exp_add (log B), Real.exp_log hB] using
    norm_peel d (by positivity) (smallDisk hL ha hδ hB hf)

variable [DecidableEq U]

lemma readout (p : Patch L a H δ f g) (d m : ℕ) : Readout L a H δ f g d m := by
  have ha := (inv_pos.mpr p.pos).trans_le p.lo
  have hw : ‖(0:ℂ) - δ‖ < a := by rw [zero_sub, norm_neg]; linarith [p.short]
  obtain ⟨⟨af0, bf0⟩, _⟩ := p.disk 0 (by simpa using ha.le)
  have hH := (norm_nonneg _).trans bf0
  have hH' : 0 < H + 1 := by linarith
  have hPB : 0 < patchBound L H d := by unfold patchBound; positivity
  have dg : Disk 0 (L+4) (log (H+1)) (fun w => g (w - δ)) :=
    smallDisk p.pos p.lo p.short hH' fun z hz =>
      let h := (p.disk z (by linarith)).2.1
      ⟨h.1, h.2.trans (by linarith)⟩
  have af : AnalyticAt ℂ (fun w => f (w - δ)) 0 :=
    (p.disk _ hw.le).1.1.comp (f := fun w => w - δ) (analyticAt_id.sub analyticAt_const)

  have start : peel d (fun w => phi δ f g d (w - δ)) = 1 := by
    have hi : expansion (fun w => f (w - δ)) * expansion (fun w => g (w - δ)) = 1 := by
      rw [← expansion_mul af dg.analytic]
      have he : (fun w => f (w - δ) * g (w - δ)) =ᶠ[𝓝 0] fun _ => 1 :=
        ((continuous_id.sub continuous_const).norm.continuousAt.eventually
          (gt_mem_nhds hw)).mono fun w hw' => (p.disk _ hw'.le).2.2
      rw [expansion_congr he, expansion_const]
      simp
    simpa [phi, band, weave_self d hi] using
      peel_canvas_local d d 0 1 (expansion (fun w => g (w - δ))) af

  have growth (z : ℂ) (hz : ‖z‖ ≤ a) :
      ‖band δ g d z‖ ≤ patchBound L H d ∧
      AnalyticAt ℂ (phi δ f g d) z ∧ ‖phi δ f g d z‖ ≤ patchBound L H d := by
    have hd : ‖δ + z‖ ≤ exp (L + 4) :=
      (norm_add_le ..).trans (by linarith [big p.pos, p.hi, p.short])
    have hl : 0 ≤ L + 4 := by linarith [p.pos]
    have h := norm_dye d hl dg hl hd
    rw [Real.exp_add, Real.exp_log hH'] at h
    have h' : (H+1) * ‖band δ g d z‖ ≤ patchBound L H d :=
      (mul_le_mul_of_nonneg_left h hH'.le).trans (le_of_eq (by unfold patchBound; ring_nf))
    obtain ⟨haf, hbf⟩ := (p.disk z hz).1
    refine ⟨le_trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith)) h', analytic_mul haf ?_, ?_⟩
    · exact (analytic_dye _ _).comp (analyticAt_const.add analyticAt_id)
    · exact (Matrix.l2_opNorm_mul ..).trans
        (le_trans (mul_le_mul_of_nonneg_right (hbf.trans (by linarith)) (norm_nonneg _)) h')

  have arrived : peel d (fun w => hor U m (w - δ) * peel m (phi δ f g d)) =
      gate d m δ (expansion (fun w => g (w - δ))) (expansion f) := by
    have sec : peel m (phi δ f g d) =
        weave d m δ 1 (expansion (fun w => g (w - δ))) (expansion f) := by
      simpa only [one_mul] using!
        peel_canvas_local m d δ 1 (expansion (fun w => g (w - δ))) af0
    rw [gate_eq, ← sec]
    simpa only [one_mul, turn_one, add_comm (-δ), ← sub_eq_add_neg] using
      peel_packet d (-δ) 1 (peel m (phi δ f g d))
  refine ⟨fun z => ?_, start, arrived, ?_, growth, ?_⟩
  · rw [band, dye, jetMat_eq_peel dg.analytic]
  · unfold shortfall
    rw [peel_sub, start, arrived]
    · exact analytic_mul ((analytic_hor _).comp (analyticAt_id.sub analyticAt_const))
        analyticAt_const
    · exact (growth _ hw.le).2.1.comp (f := fun w => w - δ) (analyticAt_id.sub analyticAt_const)
  · have disk : Disk 0 (-log a) (log (patchBound L H d)) (phi δ f g d) := by
      intro z hz
      rw [dist_zero_right, neg_neg, Real.exp_log ha] at hz
      rw [Real.exp_log hPB]
      exact (growth z hz).2
    intro z hz
    refine ⟨(analytic_mul (analytic_hor z) analyticAt_const).sub
      (growth z (by linarith)).2.1, ?_⟩
    simpa only [Real.exp_log hPB] using! norm_tail m disk
      (z := z) (by rw [neg_neg, Real.exp_log ha]; exact hz)

lemma accuracy {c₁ : ℕ} {c : ℝ} (hc : 16 + 3*L + c ≤ c₁ * log 2)
    (p : Patch L a H δ f g) (d : ℕ) :
    ‖gate d (c₁*d) δ (expansion (fun w => g (w - δ))) (expansion f) - 1‖ ≤
      2 * (H + 1)^2 * exp (-c * d) := by
  have ha := (inv_pos.mpr p.pos).trans_le p.lo
  have hH := (norm_nonneg _).trans (p.disk 0 (by simpa using ha.le)).1.2
  have r := readout p d (c₁*d)
  rw [← r.error]
  refine (extract p.pos p.lo p.short (by unfold patchBound; positivity) r.tail d).trans ?_
  have he : (2:ℝ)^(c₁*d) = exp (c₁ * log 2 * d) := by
    rw [mul_comm _ (d : ℝ), Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), pow_mul]
  rw [patchBound, ← mul_assoc, he, mul_div_assoc, mul_assoc, ← Real.exp_sub, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) d)]

end Patch

public theorem Short.of_prerequisites : Short where
  accuracy L c := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) * log 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))
    filter_upwards [ht.eventually (eventually_ge_atTop (16 + 3*L + c))] with n hn
    intro U V _ _ _ _ a H δ f g p
    exact Patch.accuracy hn p
  readout := fun p => Patch.readout p
  extract := @Patch.extract

public theorem packetReading : PacketReading where
  multiply hf hg := analytic_mul hf hg
  evaluation _ x := analytic_hor x
  columns hf _ A := peel_right hf A

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.TaylorEvaluation
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets

/-!
# Norm estimates for rectangular jets

*Arithmetic estimates* H.4/K.3 and *p-adic Schanuel* §9. Proof side.

Uses and adapts
* OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets (e.g. `norm_jet`, `norm_toe`);
* OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Tail (`Disk.tail` at half radius here).

Related: VolumeComparison.Puiseux.FiniteCostEstimates controls jet and translation building
blocks in its height setting; here we work analytically via read-out.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open Matrix OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel.Meromorphic (Disk)
open Real (exp)
open FourierFrames.AnalyticJets (mul_exp)
open scoped Matrix.Norms.L2Operator

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {H L : ℝ} {z : ℂ}

lemma norm_hor (d : ℕ) (hL : 0 ≤ L) (hz : ‖z‖ ≤ exp L) :
    ‖hor U d z‖ ≤ exp (d * (1 + L)) := by
  change ‖(Leakage.ribbon U (fun i : Fin d => z ^ i.val)).submatrix
    (Equiv.refl U) (Equiv.prodComm U (Fin d))‖ ≤ _
  rw [l2_opNorm_submatrix_equiv, mul_add, mul_one]
  apply FourierFrames.AnalyticJets.ribbon_exp
  intro i
  rw [norm_pow, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
    (pow_le_pow_right₀ (Real.one_le_exp hL) i.isLt.le)

variable {f : ℂ → Matrix U V ℂ}

omit [DecidableEq U] in
lemma norm_peel (d : ℕ) (hL : 0 ≤ L) (hf : Disk 0 L H f) :
    ‖peel d f‖ ≤ exp (H + d * (1 + L)) := by
  let A := Leakage.rows (fun i : Fin d => tcoeff f 0 i.val)
  have he : peel d f = A.submatrix (Equiv.prodComm _ _) (Equiv.refl _) :=
    Matrix.ext fun _ _ => (Meromorphic.tcoeff_apply hf.analytic _ _ _).symm
  rw [he, l2_opNorm_submatrix_equiv]
  have b (i : Fin d) : ‖tcoeff f 0 i.val‖ ≤ exp (H + d * L) :=
    (hf.cauchy _).trans (by gcongr; exact i.isLt.le)
  refine (Leakage.norm_rows (Real.exp_nonneg _) b).trans ?_
  rw [Fintype.card_fin, show H + d * (1 + L) = d + (H + d * L) by ring, Real.exp_add (d : ℝ)]
  gcongr
  exact (Real.sqrt_le_left (Real.exp_nonneg _)).mpr (by nlinarith [Real.add_one_le_exp d])

omit [DecidableEq U] in
lemma norm_jetMat (d : ℕ) (hL : 0 ≤ L) (hf : Disk 0 L H f) :
    ‖jetMat d (expansion f)‖ ≤ exp (H + d * (2 + L)) := by
  rw [jetMat_eq_peel hf.analytic,
    show H + d * (2 + L) = (H + d * (1 + 0)) + d * (1 + L) by ring]
  apply norm_peel d hL
  intro z hz
  refine ⟨analytic_mul (hf z hz).1 (analytic_hor _), mul_exp (hf z hz).2 ?_⟩
  rw [dist_zero_right] at hz
  exact norm_hor _ le_rfl (hz.trans (Real.exp_le_exp.mpr (by linarith)))

lemma norm_onModes_turn (m d : ℕ) (hL : 0 ≤ L)
    {δ t : ℂ} (hδ : ‖δ‖ ≤ exp L) (ht : ‖t‖ ≤ exp L) :
    ‖onModes U (turn m d δ t)‖ ≤ exp (d * (2 + L) + m) := by
  rw [← peel_hor_affine, show (2:ℝ) + L = 1 + (1 + L) by ring]
  suffices h : Disk 0 0 (d * (1 + (1 + L))) (fun z => hor U d (δ + t * z)) by
    simpa using norm_peel m le_rfl h
  intro z hz
  refine ⟨(analytic_hor _).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id)),
    norm_hor _ (by linarith) ?_⟩
  rw [dist_zero_right, neg_zero, Real.exp_zero] at hz
  rw [Real.exp_add]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  nlinarith [Real.add_one_le_exp 1, Real.exp_nonneg L, norm_nonneg t]

lemma norm_onModes_le {K : Type} [Fintype K] (M : Matrix K V ℂ) :
    ‖onModes U M‖ ≤ ‖M‖ := by
  rw [onModes, l2_opNorm_kronecker]
  exact mul_le_of_le_one_left (norm_nonneg _) l2_opNorm_one_le

lemma norm_onModes [Nonempty U] {K : Type} [Fintype K] (M : Matrix K V ℂ) :
    ‖onModes U M‖ = ‖M‖ := by
  rw [onModes, l2_opNorm_kronecker, norm_one, one_mul]

lemma norm_translateMat (m d : ℕ) (hL : 0 ≤ L) {δ : ℂ} (hδ : ‖δ‖ ≤ exp L) :
    ‖translateMat m d δ‖ ≤ exp (d * (2 + L) + m) := by
  rw [← norm_onModes (U := Unit), ← turn_one]
  exact norm_onModes_turn _ _ hL hδ (by simpa using Real.one_le_exp hL)

lemma norm_stretch (d : ℕ) (hL : 0 ≤ L) (hz : ‖z‖ ≤ exp L) :
    ‖stretch d z‖ ≤ exp (d * (3 + L)) := by
  rw [show stretch d z = turn d d 0 z by simp [turn], ← norm_onModes (U := Unit),
    show d * (3 + L) = d * (2 + L) + d by ring]
  exact norm_onModes_turn _ _ hL (by simpa using Real.exp_nonneg L) hz

lemma norm_dye (d : ℕ) (hL : 0 ≤ L) (hf : Disk 0 L H f)
    {K : ℝ} (hK : 0 ≤ K) (hz : ‖z‖ ≤ exp K) :
    ‖dye d (expansion f) z‖ ≤ exp (H + d * (3 + L + K)) :=
  (mul_exp (norm_hor d hK hz) (norm_jetMat d hL hf)).trans
    (Real.exp_le_exp.mpr (le_of_eq (by ring)))

variable {g : ℂ → Matrix V U ℂ} {δ t : ℂ}

lemma norm_weave (d m : ℕ) (hL : 0 ≤ L) (hδ : ‖δ‖ ≤ exp L) (ht : ‖t‖ ≤ exp L)
    (hg : Disk 0 L H g) (hf : Disk 0 L H f) :
    ‖weave d m δ t (expansion g) (expansion f)‖ ≤ exp (2*H + (d+m) * (4+2*L)) :=
  (mul_exp (mul_exp (norm_jetMat _ hL hf) (norm_onModes_turn _ _ hL hδ ht))
    (norm_jetMat _ hL hg)).trans (Real.exp_le_exp.mpr (by nlinarith))

lemma norm_gate (d m : ℕ) (hL : 0 ≤ L) (hδ : ‖δ‖ ≤ exp L)
    (hg : Disk 0 L H g) (hf : Disk 0 L H f) :
    ‖gate d m δ (expansion g) (expansion f)‖ ≤ exp (2*H + (d+m) * (6+3*L)) := by
  rw [gate_eq]
  exact (mul_exp ((norm_onModes_le _).trans (norm_translateMat _ _ hL (by simpa using hδ)))
    (norm_weave _ _ hL hδ (by simpa using Real.one_le_exp hL) hg hf)).trans
    (Real.exp_le_exp.mpr (by nlinarith))

lemma hor_mul_peel (m : ℕ) (hf : AnalyticAt ℂ f 0) (z : ℂ) :
    hor U m z * peel m f = ∑ k ∈ Finset.range m, z ^ k • tcoeff f 0 k := by
  rw [← Fin.sum_univ_eq_sum_range]
  ext i j
  rw [mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]
  simp [hor, one_apply, peel_apply, Meromorphic.tcoeff_apply hf]

/-- Adapted from `Meromorphic.Disk.tail`. -/
lemma norm_tail (m : ℕ) (hf : Disk 0 L H f) (hz : ‖z‖ ≤ exp (-L) / 2) :
    ‖hor U m z * peel m f - f z‖ ≤ 2 * exp H / 2^m := by
  have inb : z ∈ Metric.ball (0 : ℂ) (exp (-L)) :=
    mem_ball_zero_iff.mpr (hz.trans_lt (half_lt_self (Real.exp_pos _)))
  have est k : ‖z^k • tcoeff f 0 k‖ ≤ exp H * 2⁻¹ ^ k := by
    rw [norm_smul, norm_pow]
    calc
      _ ≤ (exp (-L) / 2)^k * exp (H + k*L) := by gcongr; exact hf.cauchy k
      _ = _ := by
        rw [div_pow, ← Real.exp_nat_mul, div_mul_eq_mul_div, ← Real.exp_add, inv_pow]
        ring_nf
  have hs := Meromorphic.sum_tcoeff hf.onDisk.diff.differentiableOn inb
  simp only [sub_zero] at hs
  rw [hor_mul_peel m hf.analytic]
  exact (norm_sub_le_of_geometric_bound_of_hasSum (by norm_num) est hs m).trans
    (le_of_eq (by rw [inv_pow]; ring))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

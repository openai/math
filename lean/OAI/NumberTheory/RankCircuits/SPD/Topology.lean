module

public import OAI.NumberTheory.RankCircuits.SPD.Metric
import Mathlib.Topology.Algebra.Group.Units

/-!
# SPD topology

Convergence iff entrywise convergence. Continuity and properness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

open Real (exp)
variable (p q : SPD n)

theorem eval_le : ∀ x, q.eval x ≤ exp (dist p q) * p.eval x := by
  intro x
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [eval_flat, eval_flat, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr <|
    sub_le_iff_le_add.mp ((le_abs_self _).trans (coord_le_dist g a b i))) (sq_nonneg _)

theorem eval_ge (x : n → ℝ) : exp (-dist p q) * p.eval x ≤ q.eval x := by
  rw [dist_comm, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact eval_le ..

theorem continuous_eval_const (x : n → ℝ) : Continuous fun p : SPD n => p.eval x := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun q => p.eval_ge q x) (fun q => p.eval_le q x)
  · simpa using (show Continuous fun q => exp (-dist p q) * p.eval x by fun_prop).tendsto p
  · simpa using (show Continuous fun q => exp (dist p q) * p.eval x by fun_prop).tendsto p

theorem entry_eq_eval (i j : n) :
    p.mat i j = (p.eval (Pi.single i 1 + Pi.single j 1)
      - p.eval (Pi.single i 1) - p.eval (Pi.single j 1)) / 2 := by
  simp [eval_add]; ring

@[fun_prop]
theorem continuous_mat : Continuous (mat (n := n)) :=
  continuous_matrix fun i j => by
    simp_rw [entry_eq_eval]
    exact (((continuous_eval_const _).sub (continuous_eval_const _)).sub
      (continuous_eval_const _)).div_const _

variable {p q}

theorem tendsto_of_dsq {α : Type*} {l : Filter α} {f : α → SPD n}
    (h : Tendsto (fun i => (f i).dsq p) l (𝓝 0)) : Tendsto f l (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_eq] using h.sqrt

theorem tendsto_mat_iff {α : Type*} {l : Filter α} {f : α → SPD n} :
    Tendsto (fun i => (f i).mat) l (𝓝 p.mat) ↔ Tendsto f l (𝓝 p) := by
  refine ⟨fun h => ?_, fun h => (continuous_mat.tendsto p).comp h⟩
  apply tendsto_of_dsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun i => (f i).dsq_nonneg p) (fun i => (f i).dsq_le_defect p)
  have hi : ContinuousAt (fun A : Matrix n n ℝ => A⁻¹) p.mat := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ p.det_pos.ne'
  have H : ContinuousAt
      (fun A => ((p.mat⁻¹ - A⁻¹) * (A - p.mat)).trace) p.mat := by fun_prop
  simpa [defect, Function.comp_def] using H.tendsto.comp h

variable {α : Type*} [TopologicalSpace α]

theorem continuous_mat_iff {f : α → SPD n} :
    Continuous (fun i => (f i).mat) ↔ Continuous f := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_mat_iff]

instance : ContinuousInv (SPD n) where
  continuous_inv :=
    (show LipschitzWith 1 (fun p : SPD n => p⁻¹) from
      LipschitzWith.of_dist_le_mul fun p q => by simp [dist_inv]).continuous

@[fun_prop]
theorem continuous_eval {f : α → SPD n} {x : α → n → ℝ} (hf : Continuous f) (hx : Continuous x) :
    Continuous fun i => (f i).eval (x i) := by unfold eval; fun_prop

@[fun_prop]
theorem continuous_pull {f : α → SPD n} {g : α → GL n ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun i => (f i).pull (g i) := by
  rw [← continuous_mat_iff]; simp only [mat_pull]; fun_prop

@[fun_prop]
theorem continuous_gl : Continuous (gl (n := n)) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_mat, by simp_rw [← gl_inv, val_gl]; exact continuous_mat.comp continuous_inv⟩

@[fun_prop]
theorem continuous_scale {f : α → SPD n} {r : α → ℝ} (hf : Continuous f) (hr : Continuous r) :
    Continuous fun i => (f i).scale (r i) := by
  rw [← continuous_mat_iff]; simp only [mat_scale]; fun_prop

@[fun_prop]
theorem continuous_diagE : Continuous (diagE (n := n)) := by
  rw [← continuous_mat_iff]; simp only [mat_diagE]; fun_prop

@[fun_prop]
theorem continuous_flat {g : α → GL n ℝ} {a : α → n → ℝ}
    (hg : Continuous g) (ha : Continuous a) :
    Continuous fun i => flat (g i) (a i) := continuous_pull (continuous_diagE.comp ha) hg

@[fun_prop]
theorem continuous_logdet : Continuous (logdet (n := n)) := by
  unfold logdet
  exact Continuous.log (by fun_prop) (fun p => p.det_pos.ne')

@[fun_prop]
theorem continuous_dsq {f g : α → SPD n} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun i => (f i).dsq (g i) := by
  simp only [← dist_sq]; fun_prop
/-! ## Lines -/

theorem chord_two (p q : SPD n) :
    p.chord q 2 = p⁻¹.pull q.gl := by
  obtain ⟨g,b,rfl,rfl⟩ := exists_flat_zero p q
  rw [chord_flat, smul_zero, zero_add]
  apply gl_injective
  rw [gl_pull, star_gl, gl_inv]
  simp only [flat, gl_pull, diagE_zero, gl_one, two_smul ℝ b, gl_diagE_add]
  simp [mul_assoc]

private theorem continuous_chord_seg {f g : α → SPD n} (hf : Continuous f) (hg : Continuous g)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Continuous fun i => (f i).chord (g i) t := by
  apply continuous_iff_continuousAt.mpr
  intro i
  apply tendsto_of_dsq
  let x := (f i).chord (g i) t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun j => dsq_nonneg ..) (fun j => dsq_cat (f j) (g j) x ht)
  have e : (1-t)*(f i).dsq x + t*(g i).dsq x - t*(1-t)*(f i).dsq (g i) = 0 := by
    unfold x
    rw [dsq_chord_right, chord_comm, dsq_chord_right, dsq_comm (g i)]
    ring
  rw [← e]
  exact Continuous.tendsto (by fun_prop) i

private theorem continuous_chord_const {f g : α → SPD n} (hf : Continuous f) (hg : Continuous g)
    (t : ℝ) : Continuous fun i => (f i).chord (g i) t := by
  wlog ht : 0 ≤ t generalizing t f g
  · simp_rw [fun i => chord_comm (f i) (g i) t]
    exact this hg hf _ (by linarith)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
  induction k generalizing t with
  | zero => exact continuous_chord_seg hf hg ⟨ht, by simpa using hk.le⟩
  | succ k ih =>
    have e (i) : (f i).chord (g i) t = (f i)⁻¹.pull ((f i).chord (g i) (t/2)).gl := by
      have h := chord_chord (f i) (g i) 0 (t/2) 2
      rw [chord_zero, chord_two, show (1-(2:ℝ))*0 + 2*(t/2) = t by ring] at h
      exact h.symm
    rw [pow_succ] at hk
    simp_rw [e]
    exact continuous_pull hf.inv (continuous_gl.comp (ih (t/2) (by positivity) (by linarith)))

@[fun_prop]
theorem continuous_chord {f g : α → SPD n} {t : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ht : Continuous t) :
    Continuous fun i => (f i).chord (g i) (t i) := by
  apply continuous_iff_continuousAt.mpr
  intro i
  refine ((continuous_chord_const hf hg (t i)).tendsto i).congr_dist ?_
  simp only [dist_chord]
  simpa using (show Continuous fun j => |t j - t i| * dist (f j) (g j) by fun_prop).tendsto i

/-! ## Properness -/
open scoped Matrix.Norms.Frobenius

theorem compact_frame_box (R : ℝ) :
    IsCompact {g : GL n ℝ | ‖g.val‖ ≤ R ∧ ‖g⁻¹.val‖ ≤ R} := by
  let S := {A : Matrix n n ℝ | ‖A‖ ≤ R}
  have h : IsCompact S := by
    simpa [Metric.closedBall, S] using! isCompact_closedBall (0 : Matrix n n ℝ) R
  have h' : IsCompact (MulOpposite.unop ⁻¹' S) :=
    MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr h
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage (h.prod h')

theorem norm_of_orth {g : GL n ℝ} (h : g.valᵀ = g⁻¹.val) :
    ‖g.val‖ = √(Fintype.card n) := by
  rw [← Real.sqrt_sq (norm_nonneg _), frob_sq_trace, h, Units.mul_inv, trace_one]

theorem compact_closedBall_one (R : ℝ) :
    IsCompact (Metric.closedBall (1 : SPD n) R) := by
  have H := ((compact_frame_box (n := n) (√(Fintype.card n))).prod
    (isCompact_Icc (a := fun _ : n => -R) (b := fun _ => R))).image
    (continuous_flat continuous_fst continuous_snd)
  refine H.of_isClosed_subset Metric.isClosed_closedBall ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_comm] at hp
  obtain ⟨g,a,hg,rfl⟩ := spectral p
  refine ⟨(g,a), ⟨?_, ?_⟩, rfl⟩
  · have e := orth_of_flat hg
    exact ⟨(norm_of_orth e).le, by rw [← e, frobenius_norm_transpose]; exact (norm_of_orth e).le⟩
  · have h (i) : |a i| ≤ R := by
      apply le_trans _ hp
      simpa [← hg] using coord_le_dist g 0 a i
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

instance : ProperSpace (SPD n) :=
  ProperSpace.of_seq_closedBall tendsto_id (Eventually.of_forall compact_closedBall_one)

@[fun_prop]
theorem continuous_logm : Continuous (logm (n := n)) := lipschitz_logm.continuous

end OAI.NumberTheory.RankCircuits.SPD

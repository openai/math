module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactTravel
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Holonomy on a log half-plane

The matrix of transport along a vertical shift tends to the exponential
when the connection matrix tends to a constant. We also prove the
resulting invariance of charpoly for periodic connections.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH


open scoped Matrix.Norms.Operator

lemma tends_exp_of_uniform_ode
    {E ι : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {f g : ι → ℝ → E} {A : E} {l : Filter ι}
    (hf : ∀ᶠ i in l, f i 0 = 1 ∧ ∀ t, HasDerivAt (f i) (g i t * f i t) t)
    (hg : ∀ ε > 0, ∀ᶠ i in l, ∀ t, dist (g i t) A < ε) :
    Tendsto (fun i => f i 1) l (𝓝 (NormedSpace.exp A)) := by
  let y : ℝ → E := fun t => NormedSpace.exp (t • A)
  have hy (t) : HasDerivAt y (A * y t) t := hasDerivAt_exp_smul_const' ..
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (fun t _ => (hy t).continuousAt.continuousWithinAt)
  let K := 1 + ‖A‖
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, gronwallBound 0 K (δ * C) (1 - 0) < ε := by
    have m := (gronwallBound_continuous_ε 0 K (1 - 0)).continuousAt.comp
      ((continuousAt_id (x := (0 : ℝ))).mul_const C)
    have n := m.eventually (gt_mem_nhds (a := ε) (by simpa [gronwallBound_ε0_δ0]))
    exact (Eventually.and (self_mem_nhdsWithin (s := Set.Ioi 0)) (n.filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  filter_upwards [hf, hg _ hδpos, hg _ one_pos] with i h hig h1
  have hd (t) : HasDerivAt (fun x => f i x - y x) (g i t * f i t - A * y t) t :=
    (h.2 t).sub (hy t)
  rw [dist_eq_norm, show NormedSpace.exp A = y 1 by simp [y]]
  refine lt_of_le_of_lt (norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (by simp [h.1, y])
    ?_ 1 (Set.right_mem_Icc.mpr zero_le_one)) hδ
  intro t ht
  have hK : ‖g i t‖ ≤ K :=
    (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans (by
      rw [← dist_eq_norm]; exact (h1 t).le)))
  rw [show g i t * f i t - A * y t =
    g i t * (f i t - y t) + (g i t - A) * y t by rw [mul_sub, sub_mul]; abel]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right hK (norm_nonneg _)))
    ((norm_mul_le ..).trans (mul_le_mul ?_ (hC t ⟨ht.1, ht.2.le⟩) (norm_nonneg _) hδpos.le)))
  rw [← dist_eq_norm]
  exact (hig t).le

lemma convex_re_lt (a : ℝ) : Convex ℝ {z : ℂ | z.re < a} :=
  convex_halfSpace_lt Complex.reCLM.isLinear _

lemma open_re_lt (a : ℝ) : IsOpen {z : ℂ | z.re < a} :=
  isOpen_lt Complex.continuous_re continuous_const

lemma periodic_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {Y : ℂ → GL n ℂ} {G : ℂ → Matrix n n ℂ} {R : Matrix n n ℂ}
    {a : ℝ} {τ u : ℂ}
    (hY : ∀ z : ℂ, z.re < a →
      HasDerivAt (fun w => (Y w).val) (-(G z * (Y z).val)) z)
    (hR : Tendsto G (comap Complex.re atBot) (𝓝 R))
    (hτ : τ.re = 0) (hper : Function.Periodic G τ)
    (hu : u.re < a) :
    ((Y u)⁻¹.val * (Y (u + τ)).val).charpoly =
      (NormedSpace.exp ((-τ) • R)).charpoly := by
  let M := fun z => (Y z)⁻¹.val * (Y (z + τ)).val
  have hd (z : ℂ) (hz : z.re < a) : HasDerivAt M 0 z := by
    have t := (deriv_GL_inv_of_ode Y (hY z hz)).mul
      ((hY (z + τ) (by simpa [hτ])).comp_add_const z τ)
    rwa [hper, Matrix.mul_assoc, Matrix.mul_neg, add_neg_cancel] at t
  have hm (z : ℂ) (hz : z.re < a) : M z = M u :=
    (open_re_lt a).is_const_of_deriv_eq_zero (convex_re_lt _).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hz hu
  let L (i t : ℝ) : ℂ := i + (t : ℂ) * τ
  have hL (i t) : (L i t).re = i := by simp [L, hτ]
  let f (i t : ℝ) := (Y (L i t)).val * (Y i)⁻¹.val
  have h : Tendsto (fun i => f i 1) atBot (𝓝 (NormedSpace.exp ((-τ) • R))) := by
    apply tends_exp_of_uniform_ode (g := fun i t => (-τ) • G (L i t))
    · filter_upwards [eventually_lt_atBot a] with i hi
      refine ⟨by simp [f, L], fun t => ?_⟩
      have d : HasDerivAt (L i) τ t := by
        simpa only [Complex.ofReal_one, one_mul] using
          ((hasDerivAt_id' t).ofReal_comp.mul_const τ).const_add (i : ℂ)
      have k := ((hY (L i t) (by rwa [hL])).scomp t d).mul_const (Y i)⁻¹.val
      rwa [smul_neg, ← neg_smul, ← Matrix.smul_mul, Matrix.mul_assoc] at k
    · intro ε hε
      filter_upwards [eventually_comap.mp (Metric.tendsto_nhds.mp
        (hR.const_smul (-τ)) ε hε)] with i hi
      exact fun t => hi _ (hL i t)
  apply Polynomial.funext
  intro x
  have h' := (continuous_id.matrix_det.tendsto _).comp
    (tendsto_const_nhds (x := Matrix.scalar n x) |>.sub h)
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds h' (by
    filter_upwards [eventually_lt_atBot a] with i hi
    change Matrix.det (_ - M u) = Matrix.det (_ - f i 1)
    rw [← Matrix.eval_charpoly, ← Matrix.eval_charpoly, ← hm i (by simpa)]
    simp only [f, L, Complex.ofReal_one, one_mul]
    rw [Matrix.charpoly_mul_comm])

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

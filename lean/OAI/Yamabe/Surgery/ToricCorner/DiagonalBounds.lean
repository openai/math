module

public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalPair
public import OAI.Yamabe.Surgery.ToricCorner.ShearStatic
public import OAI.Yamabe.Surgery.ToricCorner.Bounds
import OAI.Yamabe.Surgery.ToricCorner.ExceptionalDiagonal

namespace OAI

/-!
# Static pin product estimates

This block has zero torsion and bounded weight gradient.
-/

noncomputable section

namespace Yamabe.Surgery.ToricCorner.ExceptionalProfile

open scoped Matrix ContDiff

public theorem pair_symm (s : ℝ) (p : Vec) : (pairPinchedCollar s p).matrix.IsSymm := block_symm ..

public theorem pair_contDiff {s : ℝ} (_hs : 0 < s) : ContDiff ℝ ∞ (pairPinchedCollar s) := by
  have hj := j_contDiff
  have hv := v_contDiff
  rw [contDiff_iff_contDiffAt]
  intro p
  refine block_smooth ?_ ?_ ?_
  · unfold U
    fun_prop
  · unfold U
    fun_prop
  · unfold V
    fun_prop

namespace Pair

variable {s : ℝ} (hs : 0 < s) (p : Vec)
include hs

private theorem frame :
    Frame (pairPinchedCollar s) p s s (j (p 0 / s)) (j (p 1 / s)) :=
  ⟨hs, hs, j_pos _, j_pos _, rfl, fun _ => ⟨rfl,rfl⟩⟩

private theorem log :
    (pairPinchedCollar s p).logWeight = ell (p 0 / s) + ell (p 1 / s) := by
  rw [(frame hs p).log_weight,
    show (pairPinchedCollar s p).2 = V s (p 0) + V s (p 1) by rfl]
  unfold ell V
  ring

private theorem weight_eq :
    (pairPinchedCollar s p).weight = weight (p 0 / s) * weight (p 1 / s) := by
  rw [MetricCoefficients.weight, log hs, Real.exp_add, exp_ell, exp_ell]

private theorem zx : Jet p s s (fun q => q 0 / s) 1 0 :=
  ((Jet.zero ..).div_const s).refine (div_self hs.ne') (zero_div _)

private theorem zy : Jet p s s (fun q => q 1 / s) 0 1 :=
  ((Jet.one ..).div_const s).refine (zero_div _) (div_self hs.ne')

private theorem tiny : SmallDefects (pairPinchedCollar s) p 0 := by
  have F := frame hs p
  have dj := j_contDiff.differentiable (by simp)
  constructor
  · have dx := ((zx hs p).chain (dj _).hasDerivAt).div_const (s^2)
    have dy := ((zy hs p).chain (dj _).hasDerivAt).div_const (s^2)
    apply le_of_sq_le_sq _ le_rfl
    rw [F.P_sq dx dy]
    simp
  · have dx := ((zx hs p).chain (v_hasDerivAt _)).add (Jet.const _ _ _ (Real.log s))
    have dy := ((zy hs p).chain (v_hasDerivAt _)).add (Jet.const _ _ _ (Real.log s))
    apply le_of_sq_le_sq _ le_rfl
    rw [F.Q_sq (x := 0) (y := 0) ((dx.add dy).refine (by ring) (by ring))]
    simp

private def lengthGradientSq (z : ℝ) := (deriv ell z)^2 / j z

private theorem grad :
    logWeightGradientNorm (pairPinchedCollar s) p ^ 2 = lengthGradientSq (p 0 / s) + lengthGradientSq (p 1 / s) := by
  have dl := ell_smooth.differentiable (by simp)
  have d := ((zx hs p).chain (dl _).hasDerivAt).add
    ((zy hs p).chain (dl _).hasDerivAt)
  simp only [mul_zero, mul_one, add_zero, zero_add] at d
  exact (frame hs p).gR_sq (d.congr (Filter.Eventually.of_forall (log hs)))

omit hs in
private theorem cost_bound : ∃ D, ∀ z, lengthGradientSq z ≤ D := by
  have hc : Continuous lengthGradientSq :=
    ((contDiff_infty_iff_deriv.mp ell_smooth).2.continuous.pow 2).div
      j_contDiff.continuous (fun z => (j_pos z).ne')
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).image hc |>.bddAbove
  refine ⟨max D 0, ?_⟩
  intro z
  rcases le_or_gt |z| 1 with hz|hz
  · exact le_trans (hD ⟨z, abs_le.mp hz, rfl⟩) (le_max_left ..)
  · simp [lengthGradientSq, deriv_ell_tail hz]

end Pair

public theorem pair_stats :
    ∃ C, 1 ≤ C ∧ ∀ s, 0 < s → ∀ p,
      Bounds (pairPinchedCollar s) p C (max |p 0| s) (max |p 1| s) ∧ SmallDefects (pairPinchedCollar s) p 0 := by
  obtain ⟨W,hW,hWb⟩ := weight_bounds
  obtain ⟨D,hD⟩ := Pair.cost_bound
  let C := max 1600 (max (W*W) (D+D))
  have hpin : 1600 ≤ C := le_max_left ..
  have hc : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 1600).trans hpin
  have h2 : 2 ≤ C := (by norm_num : (2:ℝ) ≤ 1600).trans hpin
  have hW2 : W*W ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hD2 : D+D ≤ C := (le_max_right ..).trans (le_max_right ..)
  have hW0 := zero_lt_one.trans_le hW
  have hC0 := zero_le_one.trans hc
  refine ⟨C,hc,?_⟩
  intro s hs p
  have F := Pair.frame hs p
  have T := Pair.tiny hs p
  refine ⟨?_, T⟩
  refine {
    good := F.good
    lower := ?_
    upper := ?_
    balanced := ?_
    p_le := T.1.trans (by norm_num)
    q_le := T.2.trans hC0
    grad := ?_
  }
  · refine (inv_anti₀ (mul_pos hW0 hW0) hW2).trans ?_
    rw [mul_inv, Pair.weight_eq hs]
    exact mul_le_mul (hWb _).1 (hWb _).1 (by positivity) (weight_pos _).le
  · rw [Pair.weight_eq hs]
    exact (mul_le_mul (hWb _).2 (hWb _).2 (weight_pos _).le hW0.le).trans hW2
  · constructor
    · rw [F.mat]
      exact (U_max hs _).trans hpin
    · rw [F.mat]
      exact (U_max hs _).trans hpin
    · rw [F.inv]
      exact (inv_U_upper hs _).trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    · rw [F.inv]
      exact (inv_U_upper hs _).trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  · apply le_of_sq_le_sq _ hC0
    rw [Pair.grad hs]
    exact ((add_le_add (hD _) (hD _)).trans hD2).trans (le_self_pow₀ hc (by decide))

private theorem tr (a b c d : ℝ) :
    (!![a,b;c,d])ᵀ = !![a,c;b,d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem pull (s a b c d : ℝ) (p : Vec) :
    pullCoord !![a,b;c,d] (pairPinchedCollar s) p =
      let x := a * p 0 + b * p 1
      let y := c * p 0 + d * p 1
      MetricCoefficients.pack (!![a,c;b,d] * !![U s x,0;0,U s y] * !![a,b;c,d])
        (V s x + V s y - Real.log (a*d-b*c)) := by
  rw [pullCoord, MetricCoefficients.pull, tr, Matrix.det_fin_two]
  have hx : (!![a,b;c,d] *ᵥ p) 0 = a * p 0 + b * p 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hy : (!![a,b;c,d] *ᵥ p) 1 = c * p 0 + d * p 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [pairPinchedCollar, hx, hy]
  rfl

public theorem pair_swap (s : ℝ) :
    pairPinchedCollar s = pullCoord switch (pairPinchedCollar s) := by
  unfold switch
  funext p
  rw [pull]
  simp [pairPinchedCollar, add_comm]

public theorem pair_cross (s : ℝ) :
    pairPinchedCollar s = pullCoord (Bend.cross .zero) (pairPinchedCollar s) := by
  rw [Bend.cross, Bend.d]
  funext p
  rw [pull]
  simp [pairPinchedCollar, U_neg, V_neg]

open Filter Topology

public theorem pair_plain {s : ℝ} {a : Seam} {p : Vec} (hs : 0 < s)
    (ha : a.bend = .zero) (hp : s < p 1) :
    pairPinchedCollar s =ᶠ[𝓝 p] a.plain s := by
  have h : a.amt = 0 := by simp [Seam.amt, ha, Bend.d]
  filter_upwards [(continuous_apply 1).continuousAt.eventually (lt_mem_nhds hp)] with q hq
  have hy : s ≤ |q 1| := hq.le.trans (le_abs_self _)
  rw [pairPinchedCollar, U_tail hs hy, V_tail hs hy]
  simp [Seam.plain, h]

end Yamabe.Surgery.ToricCorner.ExceptionalProfile

end

end OAI

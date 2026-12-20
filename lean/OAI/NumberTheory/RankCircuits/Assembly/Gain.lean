module

public import OAI.NumberTheory.RankCircuits.Assembly.Param

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology

namespace Param

def gain (r m v k : ℝ) : ℝ :=
  let t := (x r m 0).shear k
  m/2 * (dsq r t (y v) - dsq r t (x r m v) - dsq r (x r m v) (y v))

private theorem tilted (a k : ℝ) :
    ∃ z, exp z = exp a + k^2 ∧
      (SPD.hv a 0 k).pull SPD.swapXY = SPD.hv (a-z) z (k * exp (-z)) := by
  let t := (SPD.hv a 0 k).pull SPD.swapXY
  have ez : exp t.logV = exp a + k^2 := by
    simp [t, SPD.exp_logV, SPD.mat_swap, SPD.mat_hv]
  have eh : t.logH = a - t.logV := by
    simp [t,SPD.logH,SPD.logdet_swap,SPD.logdet_hv]
  have ek : t.theta = k * exp (-t.logV) := by
    simp [t,SPD.theta,exp_neg,SPD.exp_logV,SPD.mat_swap,SPD.mat_hv,div_eq_mul_inv]
  refine ⟨t.logV, ez, ?_⟩
  rw [← eh,← ek,t.hv_coords]

variable {r m : ℝ}

private theorem gain_bound (hr : 0 < r) (hm : 0 < m) (v k) :
    (r - m * exp (-v/2)) * (k^2 / (exp (r/m) + k^2)) ≤ gain r m v k := by
  let a := r/m
  obtain ⟨z,ez,et⟩ := tilted a k
  have gap : k^2 * exp (-z) ≤ z - a := by
    have h := add_one_le_exp (a-z)
    rw [exp_sub] at h
    rw [exp_neg]
    cash [exp_pos z]
  have lo := SPD.coord_le_dsq_hv (a-z) z v 0 (k*exp (-z)) 0
  have hi := SPD.dsq_hv_le (a-z) z v a (k*exp (-z)) 0
  rw [show (z-(a-z)+a-v)/2 = -v/2+z by cash,
    show exp (-v/2+z) * (0-k*exp (-z))^2 = exp (-v/2)*(k^2 * exp (-z)) by
      rw [exp_add,exp_neg z]
      field_simp
      ring] at hi
  have er : m*a = r := by cash
  rw [show k^2 / (exp (r/m) + k^2) = k^2 * exp (-z) by rw [exp_neg,ez,div_eq_mul_inv]]
  unfold gain
  rw [dsq_theta _ (x r m v) (y v) rfl]
  simp only [dsq,shear,x,y,row,zero_add]
  rw [← SPD.dsq_pull _ (SPD.hv 0 v 0) SPD.swapXY,
      ← SPD.dsq_pull _ (SPD.hv (r/m) v 0) SPD.swapXY,et,
      SPD.swap_hv_zero, SPD.swap_hv_zero]
  linear_combination (m/2)*lo + (m/2)*hi + r*gap - (z-a)*er

end Param

/-- Parameters for chamber closure. -/
structure Gear (r : ℝ) where
  m : ℝ
  hm : 1 ≤ m
  v : ℝ
  g : ℝ
  hg : 0 < g
  bracket : ∀ᶠ k in 𝓝 (0:ℝ), g * k^2 ≤ Param.gain r m v k

namespace Gear

variable {r : ℝ}

def charge (G : Gear r) : ℝ := G.m * r * (exp (2/G.m) - 1)

theorem charge_nonneg (G : Gear r) (hr : 0 < r) : 0 ≤ G.charge := by
  cash [G.hm,one_le_exp (show 0 ≤ 2/G.m by cash [G.hm])] unfold [charge]

theorem choose (hr : 0 < r) {c : ℝ} (hc : c < r) :
    ∃ G : Gear r, G.charge - 4*G.g < -2*c := by
  let g := (3*r + max c 0)/4
  have hg : 0 < g := by cash
  have h : ∀ᶠ m in atTop, 2*r*exp (2/m)-4*g < -2*c := by
    have hh := ((tendsto_const_nhds.div_atTop tendsto_id (a := (2:ℝ))).rexp.const_mul (2*r)).sub_const (4*g)
    exact hh.eventually (gt_mem_nhds (by rw [exp_zero]; cash))
  have h' : ∀ᶠ m in atTop, g * exp (r/m) < r :=
    ( (tendsto_const_nhds.div_atTop tendsto_id).rexp.const_mul g).eventually
      (gt_mem_nhds (by rw [exp_zero]; cash))
  obtain ⟨m,hm,h₁,h₂⟩ := ((eventually_ge_atTop 1).and (h.and h')).exists
  have ev : ∀ᶠ a in atBot, m * exp a < r - g * exp (r/m) :=
    (tendsto_exp_atBot.const_mul m).eventually (gt_mem_nhds (by cash))
  obtain ⟨a,ha⟩ := ev.exists
  have hc : Continuous fun k : ℝ => g * (exp (r/m) + k^2) := by fun_prop
  refine ⟨⟨m,hm,-2*a,g,hg,?_⟩,?_⟩
  · filter_upwards [(hc.tendsto 0).eventually
      (gt_mem_nhds (a := r - m * exp a) (by cash))] with k hk
    apply le_trans _ (Param.gain_bound hr (by cash) _ _)
    rw [show -(-2*a)/2 = a by cash]
    cash [exp_pos (r/m), g * k^2]
  · change m*r*(exp (2/m)-1) - 4*g < -2*c
    have hh := add_one_le_exp (-(2/m))
    rw [exp_neg] at hh
    have hu : m*(exp (2/m)-1) ≤ 2*exp (2/m) := by cash [exp_pos (2/m)]
    cash

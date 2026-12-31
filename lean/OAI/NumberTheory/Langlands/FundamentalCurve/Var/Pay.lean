module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Crown
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tuning
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons.Support

/-!
# Carrier width and income
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Matching Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D} {E : N}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
variable {w : Ctx Noise} {X Y : M.Sq w.pos} {x : M.Probe w.pos}
variable {σ : Type} [Fintype σ] {r : Roster w E σ}

private lemma pay_rate {f : ℝ → ℝ} {y} (d : HasDerivAt f y 0) (η : ℝ) (p : 0 < η) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), |f h - f 0 - h*y| ≤ h*η := by
  have t := hasDerivAt_iff_tendsto_slope.mp d
  refine Eventually.mp (nhdsGT_le_nhdsNE _ (t.eventually (Metric.ball_mem_nhds y p)) : ∀ᶠ h in 𝓝[>] (0:ℝ),
    slope f 0 h ∈ Metric.ball y η) ?_
  filter_upwards [self_mem_nhdsWithin] with h (ph : 0 < h) b
  rw [Metric.mem_ball, Real.dist_eq, slope_def_field, sub_zero,
    div_sub' ph.ne', abs_div, abs_of_pos ph, div_lt_iff₀ ph] at b
  simpa [mul_comm] using b.le

private lemma step (Y : M.Sq w.pos) :
    HasDerivAt (fun h : ℝ => center M w + h • Y) Y 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add (center M w)

namespace Arc
variable (D)

omit [Fintype σ] in
lemma deriv_level (r : Roster w E σ) (j)
    {z : ℝ → M.Sq w.pos} (p : M.PD ((r.mat j).one M (z 0))) (d : HasDerivAt z Y 0) :
    HasDerivAt (fun h => D.level r j (z h))
      (D.level r j (z 0) * M.eval ((r.mat j).price M (z 0)) Y) 0 := by
  unfold level success
  exact (((deriv_yield p d).const_mul _).mul_const _).congr_deriv (by ring)

lemma deriv_field (r : Roster w E σ) (Y : M.Sq w.pos) :
    HasDerivAt (fun h => ∑ j, D.level r j (center M w + h • Y))
      (D.proceeds r (center M w) Y) (0:ℝ) := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  simpa using D.deriv_level r j (by simpa using pd_one_center M (r.mat j)) (step Y)

variable [SurfaceTheorem] [HeraldTheorem]

lemma width (s : r.Split) (p : M.PSD Y) (η) (pη : 0 < η) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      |D.mass (D.runner r .univ) ((g.star w).turn Y h) -
        D.mass (D.runner r .univ) (g.star w).X - h * D.proceeds r (center M w) Y| ≤ h*η := by
  filter_upwards [pay_rate (D.deriv_field r Y) η pη,
    nhdsWithin_mono _ Set.Ioi_subset_Ici_self (g.turn_range p),self_mem_nhdsWithin]
    with h l t (ph : 0 < h)
  rw [D.runner_mass (s.apart _) ((g.star w).turn_legal p ph.le) (fun _ _ => t _),
    D.runner_mass (s.apart _) (g.star w).legal (by rw [g.X_star]; exact fun _ _ => pd_one_center ..),
    g.X_star,Book.turn,g.swing_star]
  simpa using l

end Arc

namespace House.Built
variable [TensorMeasured C]
variable [SurfaceTheorem] [HeraldTheorem] [PriceTheorem]
variable {H : House g V C} (b : H.Built)
include b

omit [PriceTheorem] in
lemma deriv_income (r : Roster w E σ) (Y : M.Sq w.pos) (x : M.Probe w.pos) :
    HasDerivAt (fun h => D.income r Y h x) (H.theater.euler r (M.square x) Y) 0 := by
  have e j : (len C).sb (H.theater.sector r j) = D.level r j (center M w) :=
    b.sector_level r j
  simp_rw [Stage.euler,e]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have p : M.PD ((r.mat j).one M (center M w + (0:ℝ) • Y)) := by
    simpa using pd_one_center M (r.mat j)
  refine (deriv_gradient (z := fun h => center M w + h • Y) p (step Y)
    (D.deriv_level r j (z := fun h => center M w + h • Y) p (step Y))
    (M.square x)).congr_deriv ?_
  rw [zero_smul, add_zero,price_center,M.cost_comm]

omit [PriceTheorem] in
lemma earned (r : Roster w E σ) (Y : M.Sq w.pos) (x : M.Probe w.pos)
    (η : ℝ) (p : 0 < η) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h * (H.theater.euler r (M.square x) Y - η) ≤
      D.income r Y h x - D.income r Y 0 x := by
  filter_upwards [pay_rate (b.deriv_income r Y x) η p] with h l
  linarith [(abs_le.mp l).1]

variable [GrowthTheorem]

lemma proceeds (s : r.Split) (p : M.PSD Y) :
    H.theater.d Y (H.theater.carrier r) = D.proceeds r (center M w) Y := by
  obtain ⟨x,rfl⟩ := p.sum_squares
  rw [Stage.d,map_sum,Arc.proceeds]
  simp_rw [map_sum,Finset.mul_sum,price_center]
  rw [Finset.sum_comm (f := fun j i => D.level r j _ * M.eval _ (M.square (x i)))]
  refine Finset.sum_congr rfl fun i _ => EReal.coe_eq_coe_iff.mp ?_
  have clear : (H.hall w E).Clear (H.theater.carrier r) := (b.laws b.tested).regular_carrier r
  exact (clear.square b.resident (x i)).symm.trans
    (b.sector_chime (s.apart _) ((H.hall _ _).hires (x i))).value

end House.Built
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

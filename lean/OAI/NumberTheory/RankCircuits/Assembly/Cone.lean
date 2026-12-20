module

public import OAI.NumberTheory.RankCircuits.Assembly.Param

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology

namespace Param

/-- Align to the vertical line in direction `a`: use the frame where it is the
horizontal coordinate, and take diagonal with the same detector coefficient. -/
private def view (q : Param) (a : ℝ) := (q.shear (-a)).row.pull SPD.swapXY

private def align (q : Param) (a : ℝ) : Param :=
  ⟨(view q a).logV,(view q a).logH,a,q.c⟩

variable {r : ℝ}

theorem step_add (r : ℝ) (p : Param) (s t : ℝ) :
    step r (step r p s) t = step r p (s+t) := by
  ext <;> simp [step] <;> cash

theorem L_step (r : ℝ) (p : Param) (t : ℝ) :
    L r (step r p t) = L r p * exp (b r * t) := by
  unfold L step
  rw [mul_assoc (r*p.θ^2), ← exp_add]
  congr 2
  dsimp; cash unfold [b]

-- Dominating coefficient as a function of reciprocal shear t.
private def coeff (q : Param) (t : ℝ) :=
  (exp q.h * exp q.v) / (exp q.h * t^2 + exp q.v * (q.θ*t - 1)^2)

private theorem coeff_continuous (q : Param) : Continuous (coeff q) := by
  unfold coeff
  apply Continuous.div continuous_const (by fun_prop)
  intro t
  dsimp
  cash [exp_pos q.h, exp_pos q.v]

private theorem coeff_max (q : Param) :
    ∃ t, coeff q t = q.row.mat 0 0 := by
  use exp q.v * q.θ / (exp q.h + exp q.v * q.θ ^ 2)
  have hd (t : ℝ) : exp q.h * t^2 + exp q.v * (q.θ*t - 1)^2 ≠ 0 := by
    cash [exp_pos q.h, exp_pos q.v]
  rw [coeff,row,SPD.mat_hv,div_eq_iff (hd _)]
  change _ = (exp q.h + exp q.v * q.θ ^ 2) * _
  field_simp
  ring

private theorem L_align (r : ℝ) (q : Param) {t : ℝ} (ht : t ≠ 0) :
    L r (align q t⁻¹) = r * exp q.c * coeff q t := by
  have h : t⁻¹ ^ 2 * exp (view q t⁻¹).logH = coeff q t := by
    rw [view,SPD.logH,exp_sub,SPD.logdet_swap,SPD.exp_logV,SPD.mat_swap]
    simp [row,shear,SPD.logdet_hv,SPD.mat_hv,exp_add,coeff]
    field_simp
    ring
  rw [← h,L,exp_add]
  simp only [align]
  ring

private theorem exists_align (q : Param) {H w : ℝ} (hh : H < J r q * w) :
    ∃ a ≠ 0, H < L r (align q a) * w := by
  obtain ⟨s,hs⟩ := coeff_max q
  have hf : Continuous fun t => r * exp q.c * coeff q t * w :=
    (continuous_const.mul (coeff_continuous q)).mul continuous_const
  have hn : ∀ᶠ t in 𝓝 s, H < r * exp q.c * coeff q t * w :=
    (hf.tendsto s).eventually (lt_mem_nhds (by rw [hs]; exact hh))
  have ht : ∀ᶠ t in 𝓝[≠] s, t ≠ 0 := by
    by_cases h : s = 0
    · rw [h]; exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hz,hb⟩ := (ht.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,inv_ne_zero hz,by rw [L_align _ _ hz]; exact hb⟩

private theorem dsq_align (hr : 0 < r) (q : Param) (a : ℝ) :
    ∃ C : ℝ, ∀ u ≥ (0:ℝ), dsq r q (step r (align q a) u) ≤ b r * u^2 + C := by
  let s := view q a
  refine ⟨2 * (exp (s.logV-s.logH) * s.theta^2), fun u hu => ?_⟩
  have e : exp ((s.logV-s.logH+s.logV-(s.logH+u))/2) ≤ exp (s.logV-s.logH) :=
    exp_le_exp.mpr (by cash)
  have h := SPD.dsq_hv_le s.logH s.logV (s.logH+u) s.logV s.theta 0
  rw [s.hv_coords] at h
  rw [← dsq_shear _ _ _ (-a), dsq, ← SPD.dsq_pull _ _ SPD.swapXY]
  have k : ((step r (align q a) u).shear (-a)).row.pull SPD.swapXY =
      SPD.hv (s.logH+u) s.logV 0 := by simp [step,align,shear,row,s,SPD.swap_hv_zero]
  rw [k]
  change s.dsq _ + r/2 * (q.c+2*u/r-q.c)^2 ≤ _
  cash unfold [b]

/-- If a cost would break the horizontal cone centered on `q` (paying distance
through `D`), can detect by a single vertical test (`p,t`). Strict slack. -/
theorem shoot (hr : 0 < r) (q : Param) {H D : ℝ} (hD : 0 ≤ D)
    (hh : H < J r q * exp (-√(b r) * D)) :
    ∃ p : Param, p.θ ≠ 0 ∧ H < L r p ∧
      ∃ t > (0:ℝ), D + ρ r q (step r p t) < √(b r) * t := by
  have hb := b_pos hr
  have he : ∀ᶠ s in 𝓝[>] (D/√(b r)), H < J r q * exp (b r * -s) := by
    have c : Continuous fun s => J r q * exp (b r * -s) := by fun_prop
    apply (c.continuousWithinAt).eventually
    refine lt_mem_nhds ?_
    dsimp
    rwa [show b r * -(D / √(b r)) = -√(b r) * D by cash]
  obtain ⟨s,hs,hh⟩ := (eventually_mem_nhdsWithin.and he).exists
  change D / √(b r) < s at hs
  obtain ⟨a,ha,hp⟩ := exists_align q hh
  refine ⟨step r (align q a) (-s), ha, by rwa [L_step], ?_⟩
  obtain ⟨C,hC⟩ := dsq_align hr q a
  obtain ⟨u,hu,hlarge⟩ :=
    ((eventually_ge_atTop (0:ℝ)).and
      ((tendsto_id.atTop_mul_const (show 0 < 2 * √(b r) * (√(b r) * s - D) by cash)).eventually
        (eventually_gt_atTop C))).exists
  change C < u * _ at hlarge
  refine ⟨s+u,by cash,?_⟩
  rw [step_add,show -s + (s+u) = u by cash]
  suffices ρ r q (step r (align q a) u) < √(b r)*u + (√(b r)*s-D) by cash
  apply lt_of_pow_lt_pow_left₀ 2 (by cash)
  rw [sq_ρ hr]
  apply lt_of_le_of_lt (hC u hu)
  cash

/-- The cone gives the desired horizontal minimum. -/
theorem horizontal (hr : 0 < r) {m : ℝ} (hm : 0 < m) (v D : ℝ) :
    r + m/2 * dsq r (x r m v) (y v) ≤
    J r (x r m v) * exp (-√(b r) * D) + m/2 * D^2 := by
  rw [dsq_xy hr,J_zero _ _ rfl]
  dsimp [x]
  rw [mul_assoc r, ←exp_add]
  calc
    _ ≤ r * ((r/m+2/m+-√(b r) * D)+1) + m/2 * D^2 := by
      have e : r/m+2/m = b r * (r/m) := by cash unfold [b]
      cash [(√(b r)*(r/m)-D)^2, b_pos hr, b r * (r/m)^2]
    _ ≤ _ := by gcongr; apply add_one_le_exp

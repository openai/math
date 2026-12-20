module

public import OAI.NumberTheory.RankCircuits.Freeze.Geode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth
open Arena St


namespace Mine

open Real (exp)
open Filter Topology

private theorem tip {P f d : ℝ} (pos : 0 < P)
    (h : ∀ t ∈ Set.Ioc (0:ℝ) 1, exp (3*t) * P * (1 - Real.sqrt 3 * (t*d))
      ≤ (1-t)*P + t*f) :
    5 / 2 ≤ P⁻¹*f + d^2/2 := by
  have endpt : P * (4 - Real.sqrt 3 * d) ≤ f := by
    have tend : Tendsto (fun t => P * (4 - exp (3*t) * (Real.sqrt 3 * d))) (𝓝[>] (0:ℝ))
        (𝓝 (P * (4 - Real.sqrt 3 * d))) := by
      simpa [ContinuousWithinAt] using (show ContinuousWithinAt (fun t => P * (4 - exp (3*t)*(Real.sqrt 3 * d)))
        (Set.Ioi 0) 0 by fun_prop)
    refine le_of_tendsto tend ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    rw [← mul_le_mul_iff_right₀ ht.1]
    linarith only [h t ht,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (3*t)) pos.le]
  have z := (le_inv_mul_iff₀ pos).mpr endpt
  nlinarith only [z,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sq_nonneg (Real.sqrt 3 - d)]

variable {g : Scale} {A : Arena g} {V : A.Obj}
variable {n : Type} [Fintype n] [DecidableEq n]

def TangentSlope (Y : Panel n → V.Pt) (x : n → ℝ) (J : Loss V) :=
  ∀ p F, (Y p).d F ≼ 1 →
    g.ofReal (p.price x) * (1 - g.ofReal (Real.sqrt 3) * (Y p).d F) ≤ₐ[2] J F

variable {Y : Panel n → V.Pt} {x : n → ℝ} {J : Loss V}

theorem tripod (m : Mirror Y) (hx : x ≠ 0) (p : Panel n) (F : V.Pt)
    {t : ℝ} (p0 : 0 ≤ t) (p1 : t ≤ 1) :
    (Y (p.flow x t)).d ((Y p).seg F (g.ofReal t)) ≤ₐ[2]
      g.ofReal t * (Y (p.flow x 1)).d F := by
  have u (a b) := m (p.flow x a) (p.flow x b)
  simp only [Panel.dsq_flow _ hx] at u
  have d : (Y (p.flow x t)).d ((Y p).seg (Y (p.flow x 1)) (g.ofReal t)) ≺ 1 := by
    refine near_seg (w := 3) p0 p1 (by simpa using u 0 1)
      (by simpa [mul_comm] using u 0 t) ?_
    rw [show (1-t)^2*3 = 3*(t-1)^2 by ring]; exact u _ _
  shadow_part g.R at p0
  shadow_part g.R at p1
  have h := Pt.d_seg_diag (Y p) (Y (p.flow x 1)) (Y p) F p0 p1
  rw [Pt.d_self,mul_zero,zero_add] at h
  trop only [d,h,Pt.d_triangle (Y (p.flow x t))
    ((Y p).seg (Y (p.flow x 1)) (g.ofReal t)) ((Y p).seg F (g.ofReal t))]

theorem tripod_slope (m : Mirror Y) (hx : x ≠ 0)
    (u : BelowPrice Y x J) (h : TangentSlope Y x J)
    (p : Panel n) (F : V.Pt) (bd : (Y (p.flow x 1)).d F ≼ 1)
    {t : ℝ} (p0 : 0 ≤ t) (p1 : t ≤ 1) :
    g.ofReal ((p.flow x t).price x) *
        (1 - g.ofReal (Real.sqrt 3) * (g.ofReal t * (Y (p.flow x 1)).d F)) ≤ₐ[2]
      (1 - g.ofReal t)*g.ofReal (p.price x) + g.ofReal t * J F := by
  have price := (p.flow x t).price_nonneg x
  have sq : 0 ≤ Real.sqrt 3 := by positivity
  shadow_part g.R at price
  shadow_part g.R at sq
  have td := tripod m hx p F p0 p1
  shadow_part g.R at p0
  shadow_part g.R at p1
  refine AlmostLE.trans ?_ ((h (p.flow x t) ((Y p).seg F (g.ofReal t)) (by trop)).trans ?_)
  · refine AlmostLE.mul_left_nonneg ?_ price (by trop)
    trop only [td.mul_left_nonneg sq (by trop)]
  · refine (AlmostLE.of_le (J.convex _ _ p0 p1)).trans ?_
    exact ((u p).mul_left_nonneg (sub_nonneg.mpr p1) (by trop)).add (.refl _)

theorem slope_bound (m : Mirror Y) (hx : x ≠ 0)
    (u : BelowPrice Y x J) (h : TangentSlope Y x J)
    (p : Panel n) (F : V.Pt) :
    5/2 ≤ₐ[2] (g.ofReal (p.price x))⁻¹ * J F + (Y (p.flow x 1)).d F ^ 2 / 2 := by
  have pos := p.price_pos hx
  by_cases ok : J F ≼ 1 ∧ (Y (p.flow x 1)).d F ≼ 1
  · have fin : 5/2 ≤ (p.price x)⁻¹ * sts (J F) + (sts ((Y (p.flow x 1)).d F))^2/2 := by
      refine tip pos ?_
      intro t ht
      rw [← Panel.price_flow]
      shadow_part g.R [ok.1,ok.2]
      exact tripod_slope m hx u h p F ok.2 ht.1.le ht.2
    shadow_part g.R [ok.1,ok.2] at fin
    exact fin
  · shadow_part g.R at pos
    apply AlmostLE.of_le
    by_contra! e
    exact ok (by trop)

variable [A.BoxCompact]

theorem burst_of_slope (m : Mirror Y) (hx : x ≠ 0)
    (u : BelowPrice Y x J) (h : TangentSlope Y x J)
    (p : Panel n) :
    Burst (Y p) (p.price x) J := by
  obtain ⟨q,rfl⟩ : ∃ q : Panel n, p = q.flow x 1 :=
    ⟨p.flow x (-1),by rw [← Panel.flow_add]; simp⟩
  rw [Burst, Panel.price_flow,mul_one, ← div_div,
    div_self (Real.exp_pos _).ne', one_div,cast_inv]
  have pos := q.price_pos hx
  shadow_part g.R at pos
  rw [Loss.envelope_eq,Loss.smul_apply,max_eq_left (by positivity)]
  rw [Pt.d_comm]
  exact slope_bound m hx u h q _

theorem calibrated_of_slope (m : Mirror Y) (hx : x ≠ 0)
    (u : BelowPrice Y x J) (h : TangentSlope Y x J) :
    Calibrated Y x J :=
  calibrated_of_burst m hx u (burst_of_slope m hx u h)

end Mine
end OAI.NumberTheory.RankCircuits.Igneous.Freeze

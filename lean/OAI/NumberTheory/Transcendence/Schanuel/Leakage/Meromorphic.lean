module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Lift
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Radial

/-!
# Meromorphic estimates for disk calibration

Build a damped meromorphic section and the two chart functions
(`Chart.psi`, `Chart.g`, `Chart.F`); analytic and size estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)
open Curves
open Meromorphic (Point Core)

variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L}
variable {H J : ℝ}

variable {Z : Type} [Fintype Z] [DecidableEq Z]

structure Chart (H K : ℝ) (p q : Point A Z) (band : Band Z)
    (a b B : ℝ) (D : ℕ) : Prop extends Setup H K p q band a b where
  laws : Meromorphic.TransportLaws A Z
  hB : 0 ≤ B
  bounds : Meromorphic.TransportBounds A (H+1) K B Z

namespace Chart

variable {K : ℝ} {p q : Point A Z} {band : Band Z} {a b B : ℝ} {D : ℕ}
    (c : Chart H K p q band a b B D)

-- Explicit dummy chart argument on basic definitions for shorter syntax.
def damp (_c : Chart H K p q band a b B D) : ℂ := (exp (-(B + 1300*H*D + 1)) : ℝ)

def reduce (_c : Chart H K p q band a b B D) : ℂ := (exp (-10*H*D) : ℝ)
def weight (t : ℂ) := c.damp * ((t - p.z)^(2*D))⁻¹

/-- Damped meromorphic section. Use when `w.z = t` away from the pole. -/
def psi (t : ℂ) (w : Point A Z) : ModeRow Z D :=
  c.weight t • Meromorphic.sheetTransport p q.z D w

def corr (t : ℂ) (j : Fin D) : ℂ := c.weight t * (t - q.z)^j.val

/-- Source: subtract model at p before dividing by the pole power. -/
def g (z : ℂ) : ModeRow Z D :=
  c.damp • strip (2*D)
    (fun t => Meromorphic.sheetTransport p q.z D (p.move (p.z + t)) -
      ribbon Z (fun j => (p.z + t - q.z)^j.val)) (z * a)

/-- Target: keep the undivided sheet transport for a clean jet. -/
def F (z : ℂ) : ModeRow Z D :=
  (c.damp * c.reduce) • Meromorphic.sheetTransport p q.z D (q.move (q.z + z*b))

/-- Row scaling recovering the target jet. -/
def diag (j : Fin D) : ℂ := (c.damp * c.reduce * (b:ℂ)^j.val)⁻¹

def cut (t : ℂ) := c.reduce * (t - p.z)^(2*D)

lemma norm_damp : ‖c.damp‖ = exp (-(B + 1300*H*D + 1)) := by
  rw [damp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma norm_reduce : ‖c.reduce‖ = exp (-10*H*D) := by
  rw [reduce, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma half_bound {s : ℝ} (h : s ≤ -1) : exp s ≤ 1 / 2 := by
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) e_two

lemma pow_bound {t r : ℝ} (ht : 0 ≤ t) (h : t ≤ exp r) (n : ℕ) :
    t^n ≤ exp (n*r) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ ht h n

lemma inv_pow_bound {t r : ℝ} (h : exp r ≤ t) (n : ℕ) :
    (t^n)⁻¹ ≤ exp (-(n*r)) := by
  rw [Real.exp_neg, Real.exp_nat_mul]
  exact inv_anti₀ (pow_pos (Real.exp_pos _) _) (pow_le_pow_left₀ (Real.exp_pos _).le h n)

variable {t : ℂ}
lemma dist_bound (hH : 4 ≤ H) {x y : ℂ} (hx : Core L (H+1) x) (hy : Core L (H+1) y)
    (ht : dist t x ≤ 1) : dist t y ≤ exp (3 * H) := by
  have h1 := gap hH (H+1) (3*H) (by linarith)
  have h2 : 1 ≤ exp (H+1) := Real.one_le_exp (by linarith)
  linarith only [dist_triangle t x y, dist_le_norm_add_norm x y, ht, hx.1, hy.1, h1, h2]

lemma norm_weight (away : exp (-6*H) ≤ dist t p.z) :
    ‖c.weight t‖ * max 1 (dist t p.z ^ (2*D)) ≤ exp (-(B + 1288*H*D + 1)) := by
  rw [weight, norm_mul, c.norm_damp, norm_inv, norm_pow, ← dist_eq_norm, mul_assoc]
  have h : (dist t p.z ^ (2*D))⁻¹ * max 1 (dist t p.z ^ (2*D)) ≤
      exp (-(((2*D : ℕ) : ℝ) * (-6*H))) := by
    rcases max_choice 1 (dist t p.z ^ (2*D)) with e|e
    · rw [e, mul_one]
      exact inv_pow_bound away _
    · rw [e, inv_mul_cancel₀ (pow_ne_zero _ ((Real.exp_pos _).trans_le away).ne')]
      exact Real.one_le_exp (neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [c.height])))
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply le_of_eq
  push_cast
  congr 1
  ring

lemma norm_psi (away : exp (-6*H) ≤ dist t p.z)
    (w : Point A Z) (hw : w.z = t) (core : Core L K t) :
    ‖c.psi t w‖ ≤ 1 / 2 := by
  subst t
  rw [psi, norm_smul]
  have h := c.bounds.norm_sheetTransport p q.z D w c.xCore c.yCore.1 core
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (c.norm_weight away) (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply half_bound
  have hH : 1000*(H+1) ≤ 1288*H := by linarith [c.height]
  linarith only [mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) D)]

lemma corr_small (away : exp (-6*H) ≤ dist t p.z) (near : dist t p.z ≤ 1) (j : Fin D) :
    ‖c.corr t j‖ ≤ exp (-D - 1 : ℝ) := by
  rw [corr, norm_mul, norm_pow, ← dist_eq_norm]
  have hw := (le_mul_of_one_le_right (norm_nonneg _) (le_max_left ..)).trans (c.norm_weight away)
  apply (mul_le_mul hw
    (pow_bound dist_nonneg (dist_bound c.height c.xCore c.yCore near) j.val)
    (pow_nonneg dist_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  have hj : (j.val : ℝ) ≤ D := by exact_mod_cast j.isLt.le
  have h1 := mul_le_mul_of_nonneg_right hj (show 0 ≤ H by linarith [c.height])
  have h2 := mul_le_mul_of_nonneg_right c.height (Nat.cast_nonneg (α := ℝ) D)
  linarith only [h1, h2, Nat.cast_nonneg (α := ℝ) D, c.hB]

lemma corr_one (away : exp (-6*H) ≤ dist t p.z) (near : dist t p.z ≤ 1) (j : Fin D) :
    ‖c.corr t j‖ ≤ 1 :=
  (c.corr_small away near j).trans (Real.exp_le_one_iff.mpr (by linarith))

lemma ribbon_half (away : exp (-6*H) ≤ dist t p.z) (near : dist t p.z ≤ 1) :
    ‖ribbon Z (c.corr t)‖ ≤ 1 / 2 := by
  apply (norm_ribbon (Real.exp_pos _).le (c.corr_small away near)).trans
  rw [Fintype.card_fin]
  have hD : Real.sqrt D ≤ exp D := by
    apply le_trans _ (Real.add_one_le_exp D)
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  apply (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact half_bound (by linarith)

lemma cut_one (near : dist t q.z ≤ 1) : ‖c.cut t‖ ≤ 1 := by
  rw [cut, norm_mul, norm_pow, ← dist_eq_norm, c.norm_reduce]
  apply (mul_le_mul_of_nonneg_left
    (pow_bound dist_nonneg (dist_bound c.height c.yCore c.xCore near) (2*D))
    (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_one_iff]
  push_cast
  have hH : 0 ≤ H := by linarith [c.height]
  linarith only [mul_nonneg hH (Nat.cast_nonneg (α := ℝ) D)]

lemma norm_diag (j : Fin D) : ‖c.diag j‖ ≤ exp (B + 1313*H*D + 1) := by
  rw [diag, norm_inv, norm_mul, norm_mul, c.norm_reduce, c.norm_damp, norm_pow,
    Complex.norm_of_nonneg c.bOK.pos.le, ← Real.exp_add, mul_inv, ← Real.exp_neg]
  apply (mul_le_mul_of_nonneg_left (inv_pow_bound (c.bOK.lower c.height) j.val)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  have hj : (j.val : ℝ) ≤ D := by exact_mod_cast j.isLt.le
  linarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ H by linarith [c.height])]

variable {z : ℂ}

omit [Fintype Z] [DecidableEq Z] in
lemma nz (away : exp (-6*H) ≤ dist t p.z) : t - p.z ≠ 0 :=
  sub_ne_zero.mpr (dist_pos.mp ((Real.exp_pos _).trans_le away))

lemma psi_source (away : exp (-6*H) ≤ dist t p.z) (ht : t = p.z + z*a) :
    c.psi t (p.move t) = c.g z + ribbon Z (c.corr t) := by
  have h : z * (a:ℂ) = t - p.z := by rw [ht]; abel
  have hr : ribbon Z (c.corr t) =
      c.weight t • ribbon Z (fun j : Fin D => (t - q.z)^j.val) :=
    (smul_ribbon _ _).symm
  rw [hr, g, h, strip_ne (nz away), add_sub_cancel .., smul_smul, ← weight,
    smul_sub, sub_add_cancel, psi]

lemma cut_psi (away : exp (-6*H) ≤ dist t p.z) (ht : t = q.z + z*b) :
    c.F z = c.cut t • c.psi t (q.move t) := by
  have eq : c.cut t * c.weight t = c.damp * c.reduce := by
    rw [cut, weight, mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero _ (nz away)),
      mul_one, mul_comm]
  rw [F, ← ht, psi, smul_smul, eq]

lemma psi_shift (w : Point A Z) (e : Equiv.Perm Z) :
    c.psi t (w.shift e) = e.pmat ℂ * c.psi t w := by
  rw [psi, c.laws.sheetTransport_shift, psi, Matrix.mul_smul]

lemma psi_band {w : Point A Z} (hw : Meromorphic.Band p w ≤ band) : InRow band (c.psi t w) :=
  InRow.smul (fun j => hw (c.laws.sheetTransport_band p q.z D w j)) _

include c in
lemma sheetTransport_chart (r : Point A Z) {s : ℝ} (hs : RadiusOK H s)
    (hr : Core L (H+1) r.z) :
    AnalyticOnNhd ℂ (fun t => Meromorphic.sheetTransport p q.z D (r.move (r.z+t))) (closedBall 0 s) := by
  intro t ht
  have ht' : r.z + t ∈ ball r.z (exp (-(H+1))) := by
    rw [mem_ball, add_comm r.z, dist_add_self_left]
    exact ((mem_closedBall_zero_iff.mp ht).trans hs.upper).trans_lt
      (Real.exp_lt_exp.mpr (by linarith [c.height]))
  have seg := ((convex_ball ..).segment_subset (mem_ball_self (Real.exp_pos _)) ht').trans hr.ball
  exact (c.laws.analytic_sheetTransport p q.z D r seg).comp (f := fun t => r.z + t)
    (analyticAt_const.add analyticAt_id)

lemma maps_scale {s : ℝ} (hs : 0 < s) :
    MapsTo (fun z : ℂ => z * s) (closedBall 0 1) (closedBall 0 s) :=
  fun _ hz => mem_closedBall_zero_iff.mpr
    (norm_rad (Complex.norm_of_nonneg hs.le).le (mem_closedBall_zero_iff.mp hz))

lemma analytic_F : AnalyticOnNhd ℂ c.F (closedBall 0 1) :=
  analyticOnNhd_const.smul ((c.sheetTransport_chart q c.bOK c.yCore).comp
    (analyticOnNhd_id.mul analyticOnNhd_const) (maps_scale c.bOK.pos))

lemma analytic_g : AnalyticOnNhd ℂ c.g (closedBall 0 1) := by
  unfold g
  refine analyticOnNhd_const.smul (AnalyticOnNhd.comp (g := strip _ _) ?_
    (analyticOnNhd_id.mul analyticOnNhd_const) (maps_scale c.aOK.pos))
  apply analytic_strip
  · refine (c.sheetTransport_chart p c.aOK c.xCore).sub (analyticOnNhd_l2.mpr ?_)
    intro i j t _
    exact ((((analyticAt_const.add analyticAt_id).sub analyticAt_const).pow j.1.val).mul
      analyticAt_const)
  · intro i j k hk
    simp only [Matrix.sub_apply, ribbon, of_apply, one_apply, mul_ite, mul_one, mul_zero]
    exact c.laws.principal p q.z D i j k hk

omit [DecidableEq Z] in
lemma isClosed_row (band : Band Z) (D : ℕ) :
    IsClosed {M : ModeRow Z D | InRow band M} := by
  let S : Submodule ℂ (ModeRow Z D) :=
    { carrier := {M | InRow band M}
      zero_mem' := fun _ => band.zero_mem
      add_mem' := fun h k j => band.add_mem (h j) (k j)
      smul_mem' := fun r _ h => InRow.smul h r }
  exact S.closed_of_finiteDimensional

lemma g_band (z : ℂ) : InRow band (c.g z) := by
  have aux (z : ℂ) (hz : z ≠ 0) : InRow band (c.g z) := by
    rw [g, strip_ne (mul_ne_zero hz (Complex.ofReal_ne_zero.mpr c.aOK.pos.ne'))]
    refine ((InRow.sub (fun j => ?_) (inRow_ribbon c.one _)).smul _).smul _
    exact c.xBand (band_le rfl (range_move p _) (c.laws.sheetTransport_band p q.z D _ j))
  rcases ne_or_eq z 0 with hz|rfl
  · exact aux z hz
  · have cont := (c.analytic_g 0 (by simp)).continuousAt
    exact (isClosed_row band D).mem_of_tendsto
      (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (eventually_mem_nhdsWithin.mono (fun z hz => aux z hz))

lemma diag_jet :
    Meromorphic.exactTransport p q D = (diagonal c.diag ⊗ₖ 1) * jet D c.F := by
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  ext i j
  have ha := analyticAt_l2.mp
    (c.sheetTransport_chart q c.bOK c.yCore 0 (mem_closedBall_self c.bOK.pos.le)) i.2 j
  rw [diagonal_mul, mul_one, jet_apply]
  simp only [F, Matrix.smul_apply, smul_eq_mul]
  rw [taylorSeries_const_mul, PowerSeries.coeff_C_mul,
    coeff_taylor_scale ha, c.laws.jet p q D i j, ← mul_assoc (c.damp * _), diag,
    inv_mul_cancel_left₀]
  exact mul_ne_zero (mul_ne_zero
    (norm_pos_iff.mp (c.norm_damp.symm ▸ Real.exp_pos _))
    (norm_pos_iff.mp (c.norm_reduce.symm ▸ Real.exp_pos _)))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr c.bOK.pos.ne'))

lemma analytic_psi {u : ℂ → ℂ} {l : ℂ → Point A Z}
    (hu : AnalyticAt ℂ u t) (hc : (l t).z = u t)
    (hl : ∀ᶠ s in 𝓝 t, l s = (l t).move (u s))
    (away : exp (-6*H) ≤ dist (u t) p.z) :
    AnalyticAt ℂ (fun s => c.psi (u s) (l s)) t := by
  have seg : segment ℝ (l t).z (u t) ⊆ Meromorphic.Base L := by
    rw [← hc, segment_same, singleton_subset_iff]
    exact (l t).base.property
  have sheetTransport := (c.laws.analytic_sheetTransport p q.z D (l t) seg).comp hu
  unfold psi weight
  refine AnalyticAt.smul (analyticAt_const.mul (((hu.sub analyticAt_const).pow (2*D)).inv
    (pow_ne_zero _ (nz away)))) (sheetTransport.congr ?_)
  filter_upwards [hl] with s hs
  rw [Function.comp_apply, hs]

end Chart

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

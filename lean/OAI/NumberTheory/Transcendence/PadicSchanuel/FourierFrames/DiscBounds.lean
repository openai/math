module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Modes
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Radial

/-!
# Analytic frame estimates on discs

Rescaling and damping the rows of the analytic frame controls its jets. The possible poles have
order bounded by the truncation degree.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets

open Matrix Metric
open OAI.NumberTheory.Transcendence.Schanuel Presentation Leakage
open Real (exp)
open scoped Matrix.Norms.L2Operator Kronecker

local notation "disk" => closedBall (0 : ℂ) 1

variable {ι : Type} {cl : ThermalScale ι} {V : ThermalReg cl} {a : ι}
variable {H K : ℝ} {D : ℕ}

public section

/-- Good disk for one query (in additive coordinates relative to the target).
Along the disk, we track the position `w` (relative to the source)
and a continued frame (only its agreement to the frame
at the query itself, and its good-boundary values, are required
to be witnessed). -/
structure FrameDisk (a : ι) (H K : ℝ) (x y : LocalFrame (V a)) (z : ℂ)
    (mask : Mask V) (w : ℂ → ℂ) (f : ℂ → Matrix (V a) (V a) ℂ) : Prop where
  path : AnalyticOnNhd ℂ w disk
  frame : AnalyticOnNhd ℂ f disk
  bound : ∀ t ∈ disk, ‖f t‖ ≤ exp K
  away : ∀ t ∈ disk, exp (-5*H) ≤ ‖w t‖
  near : ∀ t ∈ mask.good, ‖w t‖ ≤ exp (-4*H)
  center : w 0 = z + (y.base - x.base)
  start : f 0 = y.fore z
  finish : ∀ t ∈ mask.good, f t = (mask.perm t a).pmat ℂ * x.fore (w t)

@[expose] def HasFrameDisks (a : ι) (H K : ℝ) (x y : LocalFrame (V a)) (menu : Finset (Mask V)) : Prop :=
  ∀ z, ‖z‖ ≤ exp (-2*H) → exp (-3*H) ≤ ‖z + (y.base - x.base)‖ →
    ∃ mask ∈ menu, ∃ w f, FrameDisk a H K x y z mask w f

end -- public

lemma exists_separated_radius (hH : 100 ≤ H) (d : ℂ) :
    ∃ r : ℂ, exp (-3*H) ≤ ‖r‖ ∧ ‖r‖ ≤ exp (-2*H) ∧
      ∀ z : ℂ, ‖z‖ = 1 → exp (-3*H) ≤ ‖z*r + d‖ := by
  have b : 3 * exp (-3*H) ≤ exp (-2*H) := by
    rw [show -2*H = H + (-3*H) by ring, Real.exp_add]
    gcongr
    exact (by linarith : (3:ℝ) ≤ H+1).trans (Real.add_one_le_exp H)
  have b₀ := Real.exp_pos (-3*H)
  obtain ⟨r,lo,hi,h⟩ : ∃ r : ℝ, exp (-3*H) ≤ r ∧ r ≤ exp (-2*H) ∧
      exp (-3*H) ≤ |r - ‖d‖| := by
    by_cases hd : ‖d‖ ≤ 2 * exp (-3*H)
    · refine ⟨_, by linarith, le_rfl, le_trans ?_ (le_abs_self _)⟩
      linarith
    · refine ⟨_, le_rfl, by linarith, le_trans ?_ (neg_le_abs _)⟩
      linarith
  refine ⟨r, ?_⟩
  have e := Complex.norm_of_nonneg (b₀.le.trans lo)
  rw [e]
  refine ⟨lo,hi,fun z hz => h.trans ?_⟩
  simpa only [norm_mul, hz, one_mul, e, norm_neg, sub_neg_eq_add] using
    abs_norm_sub_norm_le (z * r) (-d)

structure DampedChart (m : Type) [Fintype m] [DecidableEq m] (D : ℕ) where
  H : ℝ
  K : ℝ
  hH : 100 ≤ H
  hK : K ≤ D*H
  hD : 1 ≤ (D:ℝ)
  x : LocalFrame m
  y : LocalFrame m
  hx : BoundedFrame H K x
  hy : BoundedFrame H K y
  r : ℂ
  lo : exp (-3*H) ≤ ‖r‖
  hi : ‖r‖ ≤ exp (-2*H)
  avoids : ∀ z : ℂ, ‖z‖ = 1 → exp (-3*H) ≤ ‖z*r + (y.base - x.base)‖

namespace DampedChart

section

variable {m : Type} [Fintype m] [DecidableEq m] (c : DampedChart m D)

/-! ### The damped rows -/

def damp : ℂ := (exp (-20*D*c.H) : ℝ)

def weight (w : ℂ) := c.damp * (w^D)⁻¹

/-- Small scalars for the source-side ribbon correction. -/
def corr (w : ℂ) (j : Fin D) := c.weight w * w ^ j.val

/-- The meromorphic section. -/
def psi (w : ℂ) (f : Matrix m m ℂ) : ModeRow m D :=
  c.weight w • row D c.x w f

/-- Source chart: strip the principal part. -/
def g (z : ℂ) : ModeRow m D :=
  c.damp • strip D (fun w => localRow D c.x c.x w - monomialRow m D w) (z*c.r)

/-- Target chart, with extra damping. -/
def F (z : ℂ) : ModeRow m D :=
  (c.damp * c.damp) • localRow D c.x c.y (z*c.r)

/-- Scaling to recover the desired target jet. -/
def boost (j : Fin D) : ℂ := (c.damp * c.damp * c.r ^ j.val)⁻¹

lemma psi_left (w : ℂ) (M f : Matrix m m ℂ) :
    c.psi w (M * f) = M * c.psi w f := by
  simp only [psi, row, Matrix.mul_smul, Matrix.mul_assoc]

lemma psi_source {z w : ℂ} (hn : w ≠ 0) (hw : z*c.r = w) :
    c.psi w (c.x.fore w) = c.g z + ribbon m (c.corr w) := by
  have hr : ribbon m (c.corr w) = c.weight w • monomialRow m D w :=
    (smul_ribbon _ _).symm
  rw [hr, g, hw, strip_ne hn, smul_smul, ← weight, smul_sub, sub_add_cancel, psi, row_local]

lemma psi_target {w z : ℂ} (hn : w ≠ 0) (hw : w = z*c.r + (c.y.base - c.x.base)) :
    c.F z = (c.damp * w^D) • c.psi w (c.y.fore (z*c.r)) := by
  rw [F, psi, smul_smul, weight, mul_mul_mul_comm c.damp,
    mul_inv_cancel₀ (pow_ne_zero _ hn), mul_one, hw]
  rfl

lemma h0 : 0 ≤ c.H := by linarith only [c.hH]

lemma total : (D:ℝ) ≤ D*c.H :=
  le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [c.hH])

lemma radius_pos : 0 < ‖c.r‖ := (Real.exp_pos _).trans_le c.lo

lemma norm_damp : ‖c.damp‖ = exp (-20*D*c.H) :=
  Complex.norm_of_nonneg (Real.exp_nonneg _)

lemma jet_F : localTransport D c.x c.y = (diagonal c.boost ⊗ₖ 1) * jet D c.F := by
  have hd : c.damp ≠ 0 := norm_pos_iff.mp (by rw [c.norm_damp]; positivity)
  have a := c.hy.analytic_local (x := c.x) (D := D) 0 (mem_closedBall_self (Real.exp_nonneg _))
  exact (c.hy.jet_local).symm.trans
    (jet_dilate a (mul_ne_zero hd hd) (norm_pos_iff.mp c.radius_pos)).symm

/-! ### Analyticity -/

lemma scale {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖z*c.r‖ ≤ exp (-2*c.H) :=
  norm_rad c.hi hz

lemma scale_maps :
    Set.MapsTo (fun z => z*c.r) disk (closedBall 0 (exp (-c.H))) :=
  fun _ hz => mem_closedBall_zero_iff.mpr ((c.scale (mem_closedBall_zero_iff.mp hz)).trans
    (Real.exp_le_exp.mpr (by linarith [c.hH])))

lemma analytic_g : AnalyticOnNhd ℂ c.g disk :=
  analyticOnNhd_const.smul
    (c.hx.analytic_strip.comp (analyticOnNhd_id.mul analyticOnNhd_const) c.scale_maps)

lemma analytic_F : AnalyticOnNhd ℂ c.F disk :=
  analyticOnNhd_const.smul
    (c.hy.analytic_local.comp (analyticOnNhd_id.mul analyticOnNhd_const) c.scale_maps)

lemma analytic_psi {w : ℂ → ℂ} {f : ℂ → Matrix m m ℂ} {t : ℂ}
    (hw : AnalyticAt ℂ w t) (hf : AnalyticAt ℂ f t) (hn : w t ≠ 0) :
    AnalyticAt ℂ (fun u => c.psi (w u) (f u)) t :=
  (analyticAt_const.mul ((hw.pow D).inv (pow_ne_zero _ hn))).smul (analytic_row hw hf)

/-! ### Estimates -/

lemma nz {w : ℂ} (hw : exp (-5*c.H) ≤ ‖w‖) : w ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le hw)

lemma pow_inv {a : ℝ} (ha : 0 ≤ a) {w : ℂ} (hw : exp (-a) ≤ ‖w‖) {j : ℕ} (hj : j ≤ D) :
    ‖(w^j)⁻¹‖ ≤ exp (D*a) := by
  rw [norm_inv, norm_pow, ← inv_pow, Real.exp_nat_mul]
  have hi := inv_anti₀ (Real.exp_pos _) hw
  rw [Real.exp_neg, inv_inv] at hi
  exact (pow_le_pow_left₀ (by positivity) hi j).trans
    (pow_le_pow_right₀ (Real.one_le_exp ha) hj)

lemma boost_bound (j : Fin D) : ‖c.boost j‖ ≤ exp (43*D*c.H) := by
  rw [boost, mul_inv, norm_mul, norm_inv, norm_mul, c.norm_damp]
  have h := pow_inv (a := 3*c.H) (by linarith [c.hH])
    (by rw [← neg_mul]; exact c.lo) j.isLt.le
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_neg, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma corr_bound {w : ℂ} (hw : exp (-5*c.H) ≤ ‖w‖) (j : Fin D) :
    ‖c.corr w j‖ ≤ exp (-15*D*c.H) := by
  rw [corr, weight, mul_assoc, ← div_eq_inv_mul, ← inv_div, div_eq_mul_inv,
    ← pow_sub₀ _ (c.nz hw) j.isLt.le,
    norm_mul, c.norm_damp]
  have h := pow_inv (a := 5*c.H) (by linarith [c.hH])
    (by rw [← neg_mul]; exact hw) (Nat.sub_le D j.val)
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

lemma corr_one {w : ℂ} (hw : exp (-5*c.H) ≤ ‖w‖) (j : Fin D) :
    ‖c.corr w j‖ ≤ 1 :=
  (c.corr_bound hw j).trans (Real.exp_le_one_iff.mpr (by linarith [c.total]))

lemma half_bound {u : ℝ} (hu : u ≤ -1) : exp u ≤ 1/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have h : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg u)).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  linarith

lemma ribbon_half {w : ℂ} (hw : exp (-5*c.H) ≤ ‖w‖) :
    ‖ribbon m (c.corr w)‖ ≤ 1/2 :=
  (ribbon_exp (c.corr_bound hw)).trans (half_bound (by linarith [c.total, c.hD]))

lemma psi_half {w : ℂ} (hw : exp (-5*c.H) ≤ ‖w‖) {f : Matrix m m ℂ} (hf : ‖f‖ ≤ exp c.K) :
    ‖c.psi w f‖ ≤ 1/2 := by
  rw [psi, row, ← Matrix.smul_mul, ← Matrix.mul_smul, monomialRow, smul_ribbon]
  exact (mul_exp (mul_exp hf (ribbon_exp (c.corr_bound hw))) (norm_truncatedMul c.h0 c.hx.aft)).trans
    (half_bound (by linarith [c.total, c.hD, c.hK]))

lemma target_factor {w z : ℂ} (hz : ‖z‖ = 1) (hw : w = z*c.r + (c.y.base - c.x.base)) :
    ‖c.damp * w^D‖ ≤ 1 := by
  have h : ‖w‖ ≤ exp (2*c.H) := calc
    ‖w‖ ≤ ‖z*c.r‖ + (‖c.y.base‖ + ‖c.x.base‖) := by
      rw [hw]; exact (norm_add_le ..).trans (by gcongr; exact norm_sub_le ..)
    _ ≤ 3*exp c.H := by
      have e : ‖z*c.r‖ ≤ exp c.H :=
        (c.scale hz.le).trans (Real.exp_le_exp.mpr (by linarith [c.hH]))
      linarith [c.hy.bound, c.hx.bound]
    _ ≤ _ := by
      rw [two_mul, Real.exp_add]
      gcongr
      linarith [Real.add_one_le_exp c.H, c.hH]
  rw [norm_mul, c.norm_damp, norm_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h D)
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
  linarith [c.total]

lemma landing {w : ℂ} (hw : ‖w‖ ≤ exp (-4*c.H)) :
    ∃ u : ℂ, ‖u‖ ≤ exp (-c.H) ∧ u*c.r = w := by
  refine ⟨w/c.r, ?_, div_mul_cancel₀ _ (norm_pos_iff.mp c.radius_pos)⟩
  rw [norm_div, div_le_iff₀ c.radius_pos]
  refine hw.trans ?_
  rw [show -4*c.H = -c.H + (-3*c.H) by ring, Real.exp_add]
  gcongr
  exact c.lo

end

/-! ### Return disks through the samples -/

variable (c : DampedChart (V a) D)

section

variable {q : LocalFrame (V a)} {z : ℂ} {mask : Mask V}
    {w : ℂ → ℂ} {f : ℂ → Matrix (V a) (V a) ℂ}
    (v : FrameDisk a c.H c.K c.x q z mask w f)
include v

lemma calm : Calm (fun t => c.psi (w t) (f t)) where
  analytic t ht := c.analytic_psi (v.path _ ht) (v.frame _ ht) (c.nz (v.away _ ht))
  norm_le t ht := by
    have h := mem_closedBall_zero_iff.mpr ht
    exact (c.psi_half (v.away _ h) (v.bound _ h)).trans (by norm_num)

lemma good (t : Circle) (ht : t ∈ mask.good) :
    ∃ (u : ℂ) (d : Fin D → ℂ), ‖u‖ ≤ exp (-c.H) ∧ (∀ j, ‖d j‖ ≤ 1) ∧
      c.psi (w t) (f t) = (mask.perm t a).pmat ℂ * (c.g u + ribbon (V a) d) := by
  obtain ⟨u,h,e⟩ := c.landing (v.near t ht)
  have hw := v.away t (by simp)
  refine ⟨u, _, h, c.corr_one hw, ?_⟩
  rw [v.finish t ht, c.psi_left, c.psi_source (c.nz hw) e]

end

lemma source {menu : Finset (Mask V)} (hs : HasFrameDisks a c.H c.K c.x c.x menu)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖c.g z‖ ≤ 1 ∧ ∃ m ∈ menu, ∃ h, Return a ⊤ c.H c.g c.F false z m h := by
  obtain ⟨m,hm,w,f,v⟩ := hs _ (c.scale hz.le)
    (by rw [sub_self, add_zero, norm_mul, hz, one_mul]; exact c.lo)
  have h0 : (0 : ℂ) ∈ disk := by simp
  have hw := v.away _ h0
  have e : z*c.r = w 0 := by rw [v.center, sub_self, add_zero]
  have eq : c.psi (w 0) (f 0) = c.g z + ribbon (V a) (c.corr (w 0)) := by
    rw [v.start, e, c.psi_source (c.nz hw) e]
  constructor
  · rw [eq_sub_iff_add_eq.mpr eq.symm]
    exact (norm_sub_le ..).trans ((add_le_add
      (c.psi_half hw (v.bound _ h0)) (c.ribbon_half hw)).trans (by norm_num))
  · exact ⟨m, hm, _, c.calm v,
      fun _ => ⟨_, c.corr_one hw, eq⟩, by simp, fun _ _ => trivial, c.good v⟩

lemma target {menu : Finset (Mask V)} (ht : HasFrameDisks a c.H c.K c.x c.y menu)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖c.F z‖ ≤ 1 ∧ ∃ m ∈ menu, ∃ h, Return a ⊤ c.H c.g c.F true z m h := by
  obtain ⟨m,hm,w,f,v⟩ := ht _ (c.scale hz.le) (c.avoids z hz)
  have eq : c.F z = (c.damp * (w 0)^D) • c.psi (w 0) (f 0) := by
    rw [v.start, c.psi_target (c.nz (v.away 0 (by simp))) v.center]
  have small := c.target_factor hz v.center
  constructor
  · rw [eq, norm_smul]
    calc
      _ ≤ 1 * ‖c.psi (w 0) (f 0)‖ := mul_le_mul_of_nonneg_right small (norm_nonneg _)
      _ = ‖c.psi (w 0) (f 0)‖ := one_mul _
      _ ≤ 1 := (c.calm v).norm_le 0 (by simp)
  · exact ⟨m, hm, _, c.calm v, by simp, fun _ => ⟨_, small, eq⟩, fun _ _ => trivial, c.good v⟩

lemma sheet {menu : Bool → Finset (Mask V)} {η : ℝ}
    (hs : HasFrameDisks a c.H c.K c.x c.x (menu false))
    (ht : HasFrameDisks a c.H c.K c.x c.y (menu true))
    (cost : 43*D*c.H ≤ 10000 * η / cl.temp a) :
    Sheet V a D ⊤ η c.H menu (localTransport D c.x c.y) c.g c.F where
  source_calm := ⟨c.analytic_g, analytic_disk_bound c.analytic_g fun z h => (c.source hs z h).1⟩
  target_calm := ⟨c.analytic_F, analytic_disk_bound c.analytic_F fun z h => (c.target ht z h).1⟩
  band _ _ _ := trivial
  returns := by
    rintro (_|_) z hz
    · exact (c.source hs z hz).2
    · exact (c.target ht z hz).2
  target_jet := ⟨_, fun j => (c.boost_bound j).trans (Real.exp_le_exp.mpr cost), c.jet_F⟩

end DampedChart

lemma exists_sheet [NeZero D] (hH : 100 ≤ H) (hK : K ≤ D*H) {η : ℝ}
    (cost : 43*D*H ≤ 10000 * η / cl.temp a)
    {x y : LocalFrame (V a)} (hx : BoundedFrame H K x) (hy : BoundedFrame H K y)
    {menu : Bool → Finset (Mask V)}
    (hs : HasFrameDisks a H K x x (menu false))
    (ht : HasFrameDisks a H K x y (menu true)) :
    ∃ g F, Sheet V a D ⊤ η H menu (localTransport D x y) g F := by
  obtain ⟨r, lo, hi, avoids⟩ := exists_separated_radius hH (y.base - x.base)
  let c : DampedChart (V a) D :=
    ⟨H, K, hH, hK, by exact_mod_cast NeZero.pos D, x, y, hx, hy, r, lo, hi, avoids⟩
  exact ⟨_, _, c.sheet hs ht cost⟩

/-! ### Rig assembly -/

open Filter Topology

public theorem blueprint (hH : 100 ≤ H)
    {D : ι → ℕ} [∀ a, NeZero (D a)] {η : ℝ} (tune : Tuned cl D η H)
    {menu : Bool → Finset (Mask V)} {g : ∀ a, ModeMat (V a) (D a)}
    (h : ∀ᶠ a in cl.U, ∃ x y, BoundedFrame H K x ∧ BoundedFrame H K y ∧ localTransport (D a) x y = g a ∧
      HasFrameDisks a H K x x (menu false) ∧ HasFrameDisks a H K x y (menu true)) :
    Nonempty (AnalyticData V D (fun _ => ⊤) η H menu g) ∧
      Tendsto (fun a => cl.temp a * Real.log ‖(g a).det‖ / Fintype.card (Fin (D a) × V a))
        cl.U (𝓝 0) := by
  constructor
  · have sheets : ∀ᶠ a in cl.U, ∃ s t, Sheet V a (D a) ⊤ η H menu (g a) s t := by
      filter_upwards [h, tune.2.2, tune.tendsto.eventually (eventually_ge_atTop (K/H))]
        with a ha b d
      obtain ⟨x,y,hx,hy,e,hs,ht⟩ := ha
      rw [← e]
      refine exists_sheet hH ((div_le_iff₀ tune.2.1).mp d) ?_ hx hy hs ht
      rw [le_div_iff₀ (cl.temp_pos _)]
      linarith only [b.2, tune.1]
    obtain ⟨p,hp,f⟩ := eventually_iff_exists_mem.mp sheets
    choose! s t spec using f
    exact ⟨s, t, eventually_of_mem hp spec⟩
  · have t : Tendsto (fun a => cl.temp a * (K+K)) cl.U (𝓝 0) := by
      simpa using (tendsto_temp_zero cl).mul_const (K+K)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
    filter_upwards [h] with a ha
    obtain ⟨x,y,hx,hy,e,_⟩ := ha
    rw [← e, mul_div_assoc, Real.norm_eq_abs, abs_mul, abs_of_pos (cl.temp_pos _), abs_div, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).mpr (det_bound hx hy))
      (cl.temp_pos _).le

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets

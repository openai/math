module

public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalDiagonal
public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalStretch
public import OAI.Yamabe.Surgery.ToricCorner.Pitch
public import OAI.Yamabe.Surgery.ToricCorner.Bounds

namespace OAI

/-!
# Diagonal ramp geometry

In model coordinates z=x/s and speed d=d log s/d log y. We compute the
torsion and log-weight-gradient costs here. All derivatives are in the
frame scaled by s,y.
-/

public noncomputable section

namespace Yamabe.Surgery.ToricCorner.ExceptionalProfile

open scoped Matrix ContDiff

@[expose] def rampAt (s d : ℝ) (p : Vec) : MetricCoefficients :=
  MetricCoefficients.pack !![U s (p 0),0;0,stretchFactor s d (p 0)/(p 1)^2]
    (V s (p 0) + Real.log (p 1))

@[expose] def ramp (w : ℝ → ℝ) (p : Vec) : MetricCoefficients :=
  rampAt (w (p 1)) (speed w (p 1)) p

theorem rampAt_contDiffAt {s d : ℝ} {p : Vec} (hs : 0 < s) (hy : 0 < p 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × Vec => rampAt q.1 q.2.1 q.2.2) (s,d,p) := by
  have hj := j_contDiff
  have hv := v_contDiff
  have hb := stretchWeight_bounds.smooth
  refine block_smooth ?_ ?_ ?_
  · unfold U
    fun_prop (disch := dsimp; positivity)
  · unfold stretchFactor
    fun_prop (disch := dsimp; positivity)
  · unfold V
    fun_prop (disch := dsimp; positivity)

private theorem smooth_speed {w : ℝ → ℝ} (hw : ValidPitch w) :
    ContDiff ℝ ∞ (speed w) :=
  (contDiff_id.mul (contDiff_infty_iff_deriv.mp hw.smooth).2).div hw.smooth
    (fun y => (hw.pos y).ne')

theorem ramp_contDiffAt {w : ℝ → ℝ} (hw : ValidPitch w) {p : Vec} (hy : 0 < p 1) :
    ContDiffAt ℝ ∞ (ramp w) p := by
  have hw' := hw.smooth
  have hd := smooth_speed hw
  exact (rampAt_contDiffAt (hw.pos _) hy).comp (f := fun x : Vec => (w (x 1), speed w (x 1), x))
    p (by fun_prop)

theorem ramp_symm (w : ℝ → ℝ) (p : Vec) : (ramp w p).matrix.IsSymm := block_symm ..

namespace Ramp

@[expose] def z (w : ℝ → ℝ) (p : Vec) : ℝ := p 0 / w (p 1)
@[expose] def e (w : ℝ → ℝ) (p : Vec) : ℝ := p 1 * deriv (speed w) (p 1)
@[expose] def k (z d : ℝ) : ℝ := 1 + d * stretchWeight z

-- Second defect component.
@[expose] def q (z d : ℝ) : ℝ := d * (1 - z^2 * j z - stretchWeight z)

-- First and second components of log-weight gradient.
@[expose] def a (z d : ℝ) : ℝ := deriv ell z + d * deriv stretchWeight z / k z d / 2
@[expose] def b (z d e : ℝ) : ℝ := -z*d * a z d + e * stretchWeight z / k z d / 2
@[expose] def gradientSq (z d e : ℝ) : ℝ := (a z d)^2 / j z + (b z d e)^2 / k z d

theorem k_ge (z : ℝ) {d : ℝ} (hd : 0 ≤ d) : 1 ≤ k z d :=
  le_add_of_nonneg_right (mul_nonneg hd (stretchWeight_bounds.nonneg z))

variable {w : ℝ → ℝ} (hw : ValidPitch w) {p : Vec} (hy : 0 < p 1)
local notation "s" => w (p 1)
local notation "y" => p 1
local notation "Z" => z w p
local notation "d" => speed w (p 1)
local notation "E" => e w p
include hw hy

theorem frame : Frame (ramp w) p s y (j Z) (k Z d) :=
  ⟨hw.pos _, hy, j_pos _, zero_lt_one.trans_le (k_ge Z (hw.speed_nonneg _)), rfl,
   fun _ => ⟨rfl,rfl⟩⟩

theorem log : (ramp w p).logWeight = ell Z + Real.log (k Z d) / 2 := by
  rw [(frame hw hy).log_weight,
    show (ramp w p).2 = v Z + Real.log s + Real.log y by rfl, ell]
  ring

theorem weight_eq : (ramp w p).weight = weight Z * Real.sqrt (k Z d) := by
  have h := (frame hw hy).hb
  rw [MetricCoefficients.weight, log hw hy, Real.exp_add, exp_ell, ← Real.log_sqrt h.le,
    Real.exp_log (Real.sqrt_pos.mpr h)]

omit hy in
private theorem width : Jet p s y (fun r => w (r 1)) 0 (d*s) := by
  refine ((Jet.one ..).chain
    (hw.smooth.differentiable (by simp) y).hasDerivAt).refine (mul_zero _) ?_
  rw [speed, div_mul_cancel₀ _ (hw.pos _).ne', mul_comm]

omit hy in
private theorem velocity : Jet p s y (fun r => speed w (r 1)) 0 E :=
  ((Jet.one ..).chain
    ((smooth_speed hw).differentiable (by simp) y).hasDerivAt).refine (mul_zero _) (mul_comm ..)

omit hy in
private theorem normal : Jet p s y (z w) 1 (-Z*d) := by
  have hs := hw.pos y
  refine ((Jet.zero ..).div (width hw) hs).refine ?_ ?_
  · simp [hs.ne']
  · unfold z
    field_simp
    simp

omit hy in
private theorem stretchFactorJet : Jet p s y (fun r => k (z w r) (speed w (r 1)))
    (d * deriv stretchWeight Z) (-Z*d*d * deriv stretchWeight Z + E * stretchWeight Z) := by
  have db := (normal hw).chain (stretchWeight_bounds.smooth.differentiable (by simp) Z).hasDerivAt
  refine ((Jet.const _ _ _ 1).add ((velocity hw).mul db)).refine ?_ ?_ <;> ring

omit hy in
private theorem xJet : ∃ u, Jet p s y (fun r => (ramp w r).1 0 0) u
    (-(d * (2 * j Z + Z * deriv j Z)) / s^2) := by
  have hs := hw.pos y
  have dj := (normal hw).chain (j_contDiff.differentiable (by simp) Z).hasDerivAt
  refine ⟨_, (dj.div (width hw).sq (pow_pos hs _)).refine rfl ?_⟩
  field_simp
  ring

private theorem yJet : ∃ u, Jet p s y (fun r => (ramp w r).1 1 1)
    (d * deriv stretchWeight Z / y^2) u := by
  refine ⟨_, ((stretchFactorJet hw).div (Jet.one ..).sq (pow_pos hy _)).refine ?_ rfl⟩
  simp

private theorem vJet : Jet p s y (fun r => (ramp w r).2)
    (j Z * Z + 0) (k Z d * (y/y) + q Z d) := by
  have hs := hw.pos y
  refine ((((normal hw).chain (v_hasDerivAt Z)).add ((width hw).log hs)).add
    ((Jet.one ..).log hy)).refine (by ring) ?_
  unfold q k
  field_simp
  ring

private theorem ellJet : Jet p s y (fun r => (ramp w r).logWeight)
    (a Z d) (b Z d E) := by
  have dl := (normal hw).chain (ell_smooth.differentiable (by simp) Z).hasDerivAt
  have dk := (stretchFactorJet hw).log (frame hw hy).hb
  have h : ∀ᶠ r : Vec in nhds p, 0 < r 1 :=
    (continuous_apply 1).continuousAt.eventually (lt_mem_nhds hy)
  refine ((dl.add (dk.div_const 2)).refine ?_ ?_).congr (h.mono fun _ hr => log hw hr)
  · unfold a
    ring
  · unfold b a
    ring

theorem pFormula : normalizedCurl (ramp w) p ^ 2 =
    (d * (2 * j Z + Z * deriv j Z))^2 / (k Z d * j Z ^ 2) +
    (d * deriv stretchWeight Z)^2 / (j Z * k Z d ^ 2) := by
  obtain ⟨_,dx⟩ := xJet (p := p) hw
  obtain ⟨_,dy⟩ := yJet hw hy
  rw [(frame hw hy).P_sq dx dy, neg_sq]

theorem qFormula : defectNorm (ramp w) p ^ 2 = q Z d ^ 2 / k Z d := by
  rw [(frame hw hy).Q_sq (vJet hw hy)]
  simp

theorem gFormula : logWeightGradientNorm (ramp w) p ^ 2 = gradientSq Z d E :=
  (frame hw hy).gR_sq (ellJet hw hy)

end Ramp

theorem ramp_P {w : ℝ → ℝ} (hw : ValidPitch w) {p : Vec} (hy : 0 < p 1) :
    normalizedCurl (ramp w) p ≤ 1 / 10000000 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Ramp.pFormula hw hy]
  exact stretchWeight_bounds.cost_le _ _ (hw.speed_nonneg _) (hw.speed_le _)

end Yamabe.Surgery.ToricCorner.ExceptionalProfile

end
end OAI

namespace OAI

/-!
# Ramp estimates

All formulas are continuous functions on a fixed compact parameter domain,
except the coordinate z may be unbounded; we use exact tail identities in z.
-/

noncomputable section

namespace Yamabe.Surgery.ToricCorner.ExceptionalProfile

open Filter
open scoped ContDiff Topology

namespace Ramp

private theorem q_tail {z : ℝ} (hz : cut ≤ |z|) (d : ℝ) : q z d = 0 := by
  have h := cut_one.trans hz
  have nz := abs_pos.mp (zero_lt_one.trans_le h)
  rw [q, stretchWeight_bounds.tail hz, j_tail h, mul_inv_cancel₀ (pow_ne_zero _ nz)]
  ring

-- Extend continuous zero formulas on open tail to include boundary cut.

private theorem closed_tail {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ z, cut < |z| → g z = 0)
    {z : ℝ} (hz : cut ≤ |z|) : g z = 0 := by
  have hc : Continuous (fun t => g (z * t)) :=
    hg.comp (continuous_const.mul continuous_id)
  rw [← mul_one z]
  apply tendsto_nhds_unique (hc.continuousAt.continuousWithinAt (s := Set.Ioi 1))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  rw [h0]
  rw [abs_mul, abs_of_pos (zero_lt_one.trans ht)]
  exact hz.trans_lt (lt_mul_of_one_lt_right
    ((zero_lt_one.trans_le cut_one).trans_le hz) ht)

private theorem dc {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg).2.continuous

private theorem dj_tail {z : ℝ} (hz : cut ≤ |z|) :
    2 * j z + z * deriv j z = 0 :=
  closed_tail ((continuous_const.mul j_contDiff.continuous).add
    (continuous_id.mul (dc j_contDiff)))
    (fun _ ht => pinchedProfile_static_tail (cut_one.trans_lt ht)) hz

private theorem db_tail {z : ℝ} (hz : cut ≤ |z|) :
    deriv stretchWeight z = 0 := by
  refine closed_tail (dc stretchWeight_bounds.smooth) ?_ hz
  intro t ht
  have e : stretchWeight =ᶠ[𝓝 t] fun _ => 0 :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds ht)).mono
      (fun _ h => stretchWeight_bounds.tail h.le)
  simp [e.deriv_eq]

/-- Pointwise size objective. A common upper bound gives the requested
bounds for weight and its derivative, for Q, and for balance at scale y. -/
private def target (z d e : ℝ) : ℝ :=
  max (k z d) (max (weight z * Real.sqrt (k z d))
    (max ((q z d)^2 / k z d) (gradientSq z d e)))

private theorem target_tail {z : ℝ} (hz : cut < |z|) (d e : ℝ) :
    target z d e = 1 := by
  have h := cut_one.trans_lt hz
  simp [target, weight_tail h.le, q_tail hz.le, gradientSq, b, a, k,
    stretchWeight_bounds.tail hz.le, db_tail hz.le, deriv_ell_tail h]

private theorem target_moderate : ∃ C, ∀ z d e : ℝ,
    0 ≤ d → d ≤ 6 → |e| ≤ 1 → target z d e ≤ C := by
  let S : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (-cut) cut ×ˢ Set.Icc 0 6 ×ˢ Set.Icc (-1) 1
  let T (p : ℝ × ℝ × ℝ) := target p.1 p.2.1 p.2.2
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have ht : ContinuousOn T S := by
    intro p hp
    have hj := j_contDiff.continuous
    have hw := weight_contDiff.continuous
    have hb := stretchWeight_bounds.smooth.continuous
    have db := dc stretchWeight_bounds.smooth
    have dl := dc ell_smooth
    have jpos := j_pos p.1
    have kpos := zero_lt_one.trans_le (k_ge p.1 hp.2.1.1)
    apply ContinuousAt.continuousWithinAt
    unfold T target q gradientSq b a k
    fun_prop (disch := first | exact kpos.ne' | exact jpos.ne')
  obtain ⟨C,hC⟩ := (hs.image_of_continuousOn ht).bddAbove
  refine ⟨max 1 C, ?_⟩
  intro z d e hd hd' he
  rcases le_or_gt |z| cut with hz|hz
  · exact le_trans (hC ⟨(z,d,e), ⟨abs_le.mp hz, ⟨hd,hd'⟩, abs_le.mp he⟩, rfl⟩)
      (le_max_right ..)
  · rw [target_tail hz]
    exact le_max_left ..

end Ramp

open Ramp

public theorem tiny_ramp {w : ℝ → ℝ} (hw : ValidPitch w) {p : Vec} (hy : 0 < p 1)
    (h : speed w (p 1) = 0 ∨ cut * w (p 1) ≤ |p 0|) :
    SmallDefects (ramp w) p 0 := by
  unfold SmallDefects
  suffices normalizedCurl (ramp w) p ^ 2 ≤ 0^2 ∧ defectNorm (ramp w) p ^ 2 ≤ 0^2 from
    ⟨le_of_sq_le_sq this.1 le_rfl, le_of_sq_le_sq this.2 le_rfl⟩
  rw [pFormula hw hy, qFormula hw hy]
  rcases h with hd | hx
  · simp [hd, q]
  · have hz : cut ≤ |z w p| := by
      have := hw.pos (p 1)
      rwa [z, abs_div, abs_of_pos this, le_div_iff₀ this]
    simp [dj_tail hz, db_tail hz, q_tail hz]

public theorem ramp_bounds :
    ∃ C, 1 ≤ C ∧ ∀ {w : ℝ → ℝ}, ValidPitch w → ∀ {p : Vec}, 0 < p 1 →
      Bounds (ramp w) p C (max |p 0| (w (p 1))) (p 1) := by
  obtain ⟨W,hW,hWb⟩ := weight_bounds
  obtain ⟨D,hD⟩ := target_moderate
  let C := max 1600 (max W D)
  have hpin : 1600 ≤ C := le_max_left ..
  have hc : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 1600).trans hpin
  have h2 : 2 ≤ C := (by norm_num : (2:ℝ) ≤ 1600).trans hpin
  have h0 := zero_lt_one.trans_le hc
  refine ⟨C, hc, ?_⟩
  intro w hw p hy
  have F := frame hw hy
  have hs := hw.pos (p 1)
  have hk := k_ge (z w p) (hw.speed_nonneg (p 1))
  have T : target (z w p) (speed w (p 1)) (e w p) ≤ C :=
    (hD _ _ _ (hw.speed_nonneg _) (hw.speed_le _) (hw.acceleration _)).trans
      ((le_max_right ..).trans (le_max_right ..))
  rw [target, max_le_iff, max_le_iff, max_le_iff] at T
  obtain ⟨khi, whi, qhi, ghi⟩ := T
  refine {
    good := F.good
    lower := ?_
    upper := by rw [weight_eq hw hy]; exact whi
    balanced := ?_
    p_le := (ramp_P hw hy).trans (by norm_num)
    q_le := by
      apply le_of_sq_le_sq _ h0.le
      rw [qFormula hw hy]
      exact qhi.trans (le_self_pow₀ hc (by decide))
    grad := by
      apply le_of_sq_le_sq _ h0.le
      rw [gFormula hw hy]
      exact ghi.trans (le_self_pow₀ hc (by decide))
  }
  · rw [weight_eq hw hy]
    have h : W ≤ C := (le_max_left ..).trans (le_max_right ..)
    exact (inv_anti₀ (zero_lt_one.trans_le hW) h).trans
      ((hWb _).1.trans (le_mul_of_one_le_right (weight_pos _).le
        (Real.one_le_sqrt.mpr hk)))
  · constructor
    · rw [F.mat]
      exact (U_max hs _).trans hpin
    · rw [F.mat]
      simpa [div_mul_cancel₀ _ (pow_ne_zero 2 hy.ne')] using khi
    · rw [F.inv]
      exact (inv_U_upper hs _).trans
        (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    · rw [F.inv]
      exact (div_le_self (sq_nonneg _) hk).trans (le_mul_of_one_le_left (sq_nonneg _) hc)

end Yamabe.Surgery.ToricCorner.ExceptionalProfile

end

end OAI

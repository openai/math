module

public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.RayAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
public import OAI.NumberTheory.Langlands.Bose.ReadAPI
public import OAI.NumberTheory.Langlands.Bose.Chord
public import OAI.NumberTheory.Langlands.Bose.BetaAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.ExposureTransfer
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Blade multiplication test

For W3. Use a common cutoff ramp everywhere. If an input fee was
lowered by cutoff, that fee plus radial triangle-inequality slack
times the cutoff slope already covers the output ramp. Otherwise
use pilot linearity modulo radial slack. A sufficiently hot common
base absorbs the slack.

Also assemble the RayAPI from preceding files.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Langlands

open Plate MT Analysis.Langlands.Square _root_.Filter Topology Langlands.EN
open Langlands.Bose (Body)

structure Blade where
  R : ℝ
  u : Profile
  b : ℝ
  L : ℂ →L[ℝ] ℝ
  eqn : ∀ a, u a = b + L (dir a)

namespace Blade

variable (S : Blade)

def line (s : ℝ) (z : ℂ) : ℝ := S.b * D z + S.L z - s

def ramp (n : ℕ) (z : ℂ) : ℝ := n * (S.R - D z)

def fee (s : ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  max (min (S.line s z) (S.ramp n z)) 0

lemma pl (s n) : IsPL (S.fee s n) := by
  have hd : IsPL D := (Body.square 1).isPL.congr
    (fun _ => by rw [Body.square_apply _ zero_le_one, one_mul])
  have l := (hd.const_mul S.b).add (.linear S.L.toLinearMap)
  exact ((l.sub (.const _)).min (((IsPL.const S.R).sub hd).const_mul _)).max (.const _)

lemma nonneg (s n z) : 0 ≤ S.fee s n z := le_max_right ..

lemma either (s n z) :
    S.ramp n z ≤ S.fee s n z ∨ S.line s z ≤ S.fee s n z :=
  (min_le_iff.mp (le_max_left ..)).symm

lemma limits {s n z} (h : 0 < S.fee s n z) :
    S.fee s n z ≤ S.line s z ∧ S.fee s n z ≤ S.ramp n z :=
  le_min_iff.mp ((max_choice ..).resolve_right h.ne').le

lemma triangle (v w : ℂ) : D (v+w) ≤ D v + D w := by
  obtain ⟨i,h⟩ := exists_proj_eq_D (v+w)
  rw [← h, proj, inner_add_right]
  exact add_le_add (proj_le_D i v) (proj_le_D i w)

/-- Infimal convolution. -/
lemma budget (s t : ℝ) (n : ℕ) {c : ℝ} (h : n ≤ c) (hb : -S.b ≤ c) (v w) :
    Body.square c (v + w) + S.fee (s+t) n (v+w) ≤
      Body.square c v + S.fee s n v + (Body.square c w + S.fee t n w) := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hc := hn.trans h
  simp only [Body.square_apply _ hc]
  have slack := sub_nonneg.mpr (triangle v w)
  have p := S.nonneg s n v
  have q := S.nonneg t n w
  rcases le_or_gt (S.fee (s+t) n (v+w)) 0 with e|e
  · linear_combination e + p + q + mul_nonneg hc slack
  obtain ⟨l,r⟩ := S.limits e
  have m := mul_le_mul_of_nonneg_right h slack
  rcases S.either s n v with x|x
  · rw [ramp] at x r
    linear_combination r + x + q + m + mul_nonneg hn (D_nonneg w)
  rcases S.either t n w with y|y
  · rw [ramp] at y r
    linear_combination r + y + p + m + mul_nonneg hn (D_nonneg v)
  · rw [line] at x y l
    rw [map_add] at l
    linear_combination l + x + y + mul_le_mul_of_nonneg_right hb slack

lemma outside {z} (h : S.R ≤ D z) (s n) : S.fee s n z = 0 :=
  max_eq_right ((min_le_right ..).trans
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr h)))

open _root_.MeasureTheory in
lemma tends (s) :
    ∀ᵐ x ∂rays, Tendsto (fun n => shadow (S.fee s n) x) atTop (𝓝 (blade S.R S.u s x)) := by
  have ne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ -Real.log S.R := by simp [ae_iff]
  filter_upwards [qm_snd.ae ne, D_coord_ae] with x hx hd
  have hne : radius x ≠ S.R :=
    fun e => hx (by rw [← e, radius, Real.log_exp, neg_neg])
  refine tendsto_const_nhds.congr' ?_
  rcases hne.lt_or_gt with h|h
  · have t : Tendsto (fun n => S.ramp n (coord x)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr (hd.trans_lt h))
    rw [blade_apply _ _ h.le]
    filter_upwards [t.eventually (eventually_ge_atTop (S.line s (coord x)))] with n hn
    rw [shadow, fee, min_eq_left hn, ← max_div_div_right (radius_pos x).le, zero_div,
      line, hd, coord, map_smul, smul_eq_mul, sub_div, S.eqn]
    rw [add_div, mul_div_cancel_right₀ _ (radius_pos x).ne', mul_div_cancel_left₀ _ (radius_pos x).ne']
  · exact Eventually.of_forall fun n => by
      change blade _ _ _ x = shadow _ _
      rw [shadow, S.outside (h.le.trans_eq hd.symm), zero_div, blade_zero _ _ h.not_ge]

variable {M s : ℝ} {q : ℕ} (h : Permit S.R S.u M q s)

include h

lemma line_le (z) : S.line s z ≤ M * D z - s := by
  obtain ⟨a,ha,e⟩ := exists_smul_dir z
  have hp := mul_le_mul_of_nonneg_right (h.le a ha) (D_nonneg z)
  rw [S.eqn] at hp
  have hz : D z * S.L (dir a) = S.L z := by rw [← smul_eq_mul, ← map_smul, e]
  rw [line]
  linear_combination hp - hz

lemma bound (n z) : S.fee s n z ≤ M * D z :=
  max_le ((min_le_left ..).trans ((S.line_le h z).trans (sub_le_self _ h.spos.le)))
    (mul_nonneg h.pos.le (D_nonneg z))

lemma energy (n z) : S.fee s n z ≤ M * S.R := by
  rcases le_total (D z) S.R with hz|hz
  · exact (S.bound h n z).trans (mul_le_mul_of_nonneg_left hz h.pos.le)
  · rw [S.outside hz]
    exact mul_nonneg h.pos.le h.rpos.le

lemma band (n) : Bose.Band (S.R/q) S.R (S.fee s n) := by
  refine ⟨div_pos h.rpos h.qpos, S.pl s n, S.nonneg s n, fun z hz => ⟨?_,?_⟩⟩
  · have hp := (hz.trans_le (S.limits hz).1).trans_le (S.line_le h z)
    exact lt_of_mul_lt_mul_left (h.score.trans_lt (sub_pos.mp hp)) h.pos.le
  · exact lt_of_not_ge fun k => hz.ne' (S.outside k s n)

lemma expose :
    Exposure q (-Real.log S.R + Real.log q) (blade S.R S.u s) (S.fee s) := by
  refine ⟨?_,fun n => ?_, ⟨M,S.bound h⟩, S.tends s⟩
  · simpa only [interval, slabBand, add_sub_cancel_right] using h.mask
  · rw [Valid, show -(-Real.log S.R + Real.log q) = Real.log S.R - Real.log q by ring,
      Real.exp_sub, Real.exp_log h.rpos, Real.exp_log h.qpos,
      mul_div_cancel₀ _ h.qpos.ne']
    exact S.band h n

end Blade

public theorem proveRayAPI [Bose.ReadAPI] [Bose.ChordAPI] [Bose.BetaAPI] [Tensor.SheetAPI]
    [SensorAPI] [ThreadAPI] [PictureAPI] : RayAPI where
  lens C _ _ hu hv h A := C.lens_order A hu hv h
  sensor {_ _ _ T} r {_} C := by
    have cal : T.Calibrated := ⟨r.abs, r.scale⟩
    refine
      { low X _ _ hy := C.low_ray X hy
        ceiling := C.ceiling_ray cal
        braid := C.braid_ray cal
        bend := C.bend_ray cal
        product := ?_ }
    intro A w q y hy R u M s t hs ht carry P
    obtain ⟨b,l,eqn⟩ := hs.pilot
    let S : Blade := ⟨R, u, b, l, eqn⟩
    have h := hs.mono (le_add_of_nonneg_right ht.spos.le)
    have x := S.expose hs
    have y' := S.expose ht
    have z := S.expose h
    refine emit_limit_ray
      ((C.exposure_limit A.lab hy x).tens (C.exposure_limit A.lab hy y'))
      (C.exposure_limit A.lab hy z) fun n => ?_
    have hc : 0 ≤ max (n:ℝ) (-S.b) := (Nat.cast_nonneg n).trans (le_max_left ..)
    rw [← emit_warm_iff (max (n:ℝ) (-S.b)), warm_tens,
      C.realize_ray A.lab hy (x.band n) hc, C.realize_ray A.lab hy (y'.band n) hc,
      C.realize_ray A.lab hy (z.band n) hc]
    exact C.emit_product cal A hy (z.band n) (S.energy h n) _ hy hy
      (x.band n) (y'.band n) _ (S.budget _ _ _ (le_max_left ..) (le_max_right ..))
      (fun i v w a => carry i a v w)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread

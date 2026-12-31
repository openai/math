module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PatchAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
import OAI.NumberTheory.Langlands.Fr.Height
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Theory
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Thick bases and short tests

Calibration in physical coordinates. Short environments give patches:
net bottom lattice against bandwidth; separation of top basis in blur-scaled
coordinates. Also bounded height in such environments.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
open Period Traj EN Digit Compression ArithmeticIntersections.Meters

open Real Matrix
open scoped Matrix.Norms.Operator

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Lab finiteKit} {m : Micro} {z : Msg ι Unit M} {K : ℝ}

private theorem offset [Fr.API p.val] (g : GL ι ℚ_[p.val]) :
    (Fr.deg (Fr.rat g) : ℝ) * logP p = -ld g := by
  rw [Fr.deg_rat, logP, ld, Padic.norm_eq_zpow_neg_valuation g.det.ne_zero, log_zpow]
  simp

theorem baseProof [∀ n : ℕ, ∀ [Fact n.Prime], Fr.API n] : ShellBaseAPI where
  log_vol := Period.log_vol
  vol_pos _ := IsML.vol_pos _
  rate E N := by rw [Fr.rate, offset]; ring

section Volume
open MeasureTheory

-- As Compression/Scaled.det_bound_aux.
omit [DecidableEq ι] in
private lemma det_bound_aux {L : V ι ≃ₗ[ℝ] V ι} {c : ℝ}
     (hc : 0 ≤ c) (hL : ∀ x, ‖L x‖ ≤ c * ‖x‖) :
    |(L.det : ℝ)| ≤ c ^ Fintype.card ι := by
  have hsubset : (L.toLinearMap '' Metric.ball 0 1) ⊆ Metric.closedBall 0 c := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hL x).trans (mul_le_of_le_one_right hc (le_of_lt (by simpa using hx)))

  have hm := measure_mono (μ := volume) hsubset
  have hp : 0 < volume (Metric.ball (0 : V ι) 1) :=
    Metric.isOpen_ball.measure_pos _ ⟨0, by simp⟩
  rw [Measure.addHaar_image_linearMap, Measure.addHaar_closedBall _ _ hc,
    ENNReal.mul_le_mul_iff_left hp.ne' measure_ball_lt_top.ne,
    ENNReal.ofReal_le_ofReal_iff (by positivity), Module.finrank_fintype_fun_eq_card] at hm
  rwa [LinearEquiv.coe_det]

private theorem ld_bound (k : 0 < K) {g : GL ι ℝ} (hg : ‖g.val‖ ≤ K) :
    ld g ≤ Nat.card ι * log K := by
  rw [Nat.card_eq_fintype_card, ld, ← log_pow]
  apply log_le_log (norm_pos_iff.mpr g.det.ne_zero)
  rw [← det_lin, Real.norm_eq_abs]
  exact det_bound_aux k.le fun x =>
    (Matrix.linfty_opNorm_mulVec ..).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg x))

private theorem volume (hz : RipeAt m K z) {Λ : Period ι} (h : Λ.Thick K) :
    |Λ.logVol| ≤ m.lg ^ 12 := by
  obtain ⟨g, b, a, c⟩ := h
  rw [← Λ.log_vol, b.vol, show Nat.card Unit = 1 by simp,
    Nat.cast_one, one_mul, det_lin, ← Real.norm_eq_abs]
  change |ld g| ≤ _
  have k : 0 < K := zero_lt_one.trans_le hz.k_ok.1
  apply le_trans (abs_le'.mpr ⟨ld_bound k a, by rw [← ld_inv]; exact ld_bound k c⟩)
  apply le_trans _ (show m.lg * m.lg ^ 10 ≤ _ from by
    rw [← pow_succ']; exact pow_le_pow_right₀ m.lg_gt.le (by decide))
  exact mul_le_mul hz.dim_le ((log_le_iff_le_exp k).mpr hz.k_ok.2) (log_nonneg hz.k_ok.1)
    m.lg_pos.le

theorem thick_base (hz : RipeAt m K z) {E : Env p ι} (h : E.Thick K) :
    |E.base| ≤ m.lg ^ 12 := by
  rw [Env.base, abs_neg]
  exact volume hz h.top

/-- Slightly sharper than asked for. -/
theorem mean [Fr.API p.val] (hz : RipeAt m K z)
    {T : Traj p ι} (h : T.Bounded K) :
    |T.mean| ≤ m.lg ^ 12 := by
  obtain ⟨D, d, g, b, hN, a, c⟩ := h
  obtain ⟨lo, _⟩ := abs_le.mp (volume hz a)
  obtain ⟨_, hi⟩ := abs_le.mp (volume hz c)
  have above := hN.lower.height_le d (.const _) hN.step
  have below := hN.upper.height_le d hN.step (.const _)
  rw [Fr.height_const, offset] at above below
  rw [logVol_atP] at lo hi
  rw [Traj.mean, offVol, abs_le]
  constructor <;> linarith

end Volume

private theorem net {Λ : Period ι} (h : Λ.Thick K) (k : 0 ≤ K) (x : V ι) :
    ∃ y ∈ Λ.ml, ‖x-y.1‖ ≤ K := by
  obtain ⟨g, b, a, -⟩ := h
  obtain ⟨x, rfl⟩ := (lin g).surjective x
  let y : V ι := fun i => (⌊x i⌋ : ℤ)
  obtain ⟨u, hu⟩ := ML.mem_proj.mp ((b y).mpr fun i => ⟨_, rfl⟩)
  refine ⟨_, hu, ?_⟩
  change ‖lin g x - lin g y‖ ≤ K
  rw [← map_sub]
  apply le_trans (Matrix.linfty_opNorm_mulVec ..)
  rw [← mul_one K]
  gcongr
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => (abs_of_nonneg (Int.fract_nonneg (x i))).le.trans (Int.fract_lt_one (x i)).le

private theorem wide (hz : RipeAt m K z) {Λ : Period ι} (h : Λ.Thick K) :
    Wide Λ.ml z.σ m.smoke := by
  obtain ⟨g, b, -, a⟩ := h
  refine ⟨_, b, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (lin g).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, lin_symm]
  apply le_trans (Matrix.linfty_opNorm_mulVec ..)
  have k : 0 < K := zero_lt_one.trans_le hz.k_ok.1
  apply le_trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))
  rw [← le_div_iff₀' k, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [le_div_iff₀' k]
  change K * |x i| ≤ _
  have h := norm_le_pi_norm (scaled z.σ x) i
  change |x i / z.σ i| ≤ _ at h
  rw [abs_div, abs_of_pos (hz.valid.pos i), div_le_iff₀' (hz.valid.pos i)] at h
  calc
    _ ≤ K * (z.σ i * ‖scaled z.σ x‖) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr; exact hz.separation i

theorem patch (big : 2 ^ 1000 ≤ m.lg) (hz : RipeAt m K z)
    {E : Env p ι} (ok : E.Ok) (h : E.Thick K) :
    Patch z E.dest (100 * K) (m.lg ^ 220) m.smoke := by
  have k := zero_lt_one.trans_le hz.k_ok.1
  refine ⟨⟨hz.valid, by positivity, ?_, ?_, hz.size, ?_, ?_, ?_, hz.peels⟩,
    ⟨Period.mark_valid .., ?_, wide hz h.top⟩⟩
  · growth [big]
  · growth [big, hz.dim_le]
  · intro i
    growth [big, k, hz.k_ok.2, hz.valid.pos i, (hz.logs i).2]
  · rw [Micro.smoke, log_exp, neg_neg]
    exact pow_le_pow_right₀ m.lg_gt.le (by decide)
  · intro s hs
    exact (hz.smooth hs).2.trans (pow_le_pow_right₀ m.lg_gt.le (by decide))
  · intro x
    rw [Env.dest, mark_J0 _ ok]
    obtain ⟨y, hy, d⟩ := net h.bot k.le x
    exact ⟨y, hy, by linarith⟩

/-! ## Error bookkeeping -/

open Filter

/-- Upstream constants fit entirely within our slack for all sufficiently
large microscopes. Use a fraction `soot^32` for the short test. -/
structure Large (m : Micro) : Prop where
  big : 2 ^ 1000 ≤ m.lg
  thermal : thermalC + 2 ≤ m.lg
  pair : pairC ≤ m.lg
  patch : patchK ≤ m.lg

lemma eventually_large : ∀ᶠ m in comap Micro.M atTop, Large m := by
  have h : Tendsto Micro.lg (comap Micro.M atTop) atTop := tendsto_log_atTop.comp tendsto_comap
  filter_upwards [h.eventually (eventually_ge_atTop (2 ^ 1000)),
    h.eventually (eventually_ge_atTop (thermalC + 2)),
    h.eventually (eventually_ge_atTop pairC),
    h.eventually (eventually_ge_atTop (patchK : ℝ))] with _ a b c d using ⟨a, b, c, d⟩

namespace Large

variable (h : Large m)
include h

lemma accuracy : Accuracy patchK (m.soot ^ 32)⁻¹ m.smoke := by
  refine ⟨?_, m.smoke_pos, ?_⟩ <;>
    growth unfold [Micro.soot, Micro.smoke] [h.big, h.patch]

lemma size : m.lg ^ 220 ≤ (m.soot ^ 32)⁻¹ := by
  growth unfold [Micro.soot] [h.big]

lemma split : m.soot ^ 32 + m.soot ^ 2 + m.soot ^ 2 ≤ m.soot := by
  growth unfold [Micro.soot] [h.big]

lemma low : m.soot ^ 32 ≤ m.soot := by linarith [h.split, sq_nonneg m.soot]

lemma low' : m.soot ^ 2 ≤ m.soot := by
  linarith [h.split, sq_nonneg m.soot, pow_nonneg m.soot_pos.le 32]

lemma norm {d a e : ℝ} (hd : d ≤ m.lg ^ 11) (ha : a - e ≤ m.lg ^ 12) :
    d - e + a + m.soot ≤ m.lg ^ 14 := by
  calc
    _ ≤ m.lg ^ 11 + m.lg ^ 12 + m.soot := by linarith
    _ ≤ _ := by growth unfold [Micro.soot] [h.big]

lemma red {d t w : ℝ} (ht : 0 ≤ t) (hw : 0 < w) (hd : d ≤ m.lg ^ 3)
    {n c r : ℝ} (hn : n ≤ m.lg ^ 220)
    (hc : c ≤ m.soot * t * w)
    (hr : r ^ 2 ≤ d * t ^ 2 * w + t ^ 2 * (w * n) / 4 + t * c) :
    r ≤ m.lg ^ 120 * t * √w := by
  growth unfold [Micro.soot] [ht, hw, hd, hn, hc, hr, h.big]

lemma chord {t w c : ℝ} (ht : 0 ≤ t) (hw : 0 < w)
    (hc : c ≤ m.soot ^ 32 * t * w) :
    pairC * √(t * c) ≤ m.soot ^ 2 * t * √w := by
  growth unfold [Micro.soot] [ht, hw, hc, h.pair, h.big]

private lemma noise (size : log (Nat.card M) ≤ m.lg ^ 220) :
    pairC * pairFactor M (m.soot ^ 32) ≤ m.soot ^ 3 := by
  growth unfold [Micro.soot, pairFactor] [h.big, h.pair, size]

lemma pair_sq {t w x y : ℝ} (ht : 0 ≤ t) (hw : 0 < w)
    (size : log (Nat.card M) ≤ m.lg ^ 220)
    (close : let E := pairC * pairFactor M (m.soot ^ 32) * t * √w;
             -(E^2) ≤ y ∧ |x - √y| ≤ E)
    (bound : y ≤ m.lg ^ 14 * t ^ 2 * w ∨ x ^ 2 ≤ 4 * (m.lg ^ 14 * t ^ 2 * w)) :
    |x ^ 2 - y| ≤ m.soot * t ^ 2 * w := by
  let E := pairC * pairFactor M (m.soot ^ 32) * t * √w
  have he : E ≤ m.soot ^ 3 * t * √w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.noise size) ht) (sqrt_nonneg _)
  change -(E^2) ≤ y ∧ |x - √y| ≤ E at close
  clear_value E
  have q : |x^2 - y| ≤ |x - √y| * (|x| + √y) + E^2 := by
    apply le_trans (abs_sub_le (x ^ 2) ((√y)^2) y)
    rw [sq_sub_sq, mul_comm (x + _), abs_mul]
    gcongr
    · simpa only [abs_of_nonneg (sqrt_nonneg _)] using abs_add_le x (√y)
    · rcases le_total 0 y with hy|hy
      · rw [sq_sqrt hy, sub_self, abs_zero]; positivity
      · rw [sqrt_eq_zero_of_nonpos hy]
        exact abs_le.mpr ⟨by nlinarith, by linarith [close.1]⟩
  apply q.trans
  rcases bound with b | b <;>
    growth unfold [Micro.soot] [ht, hw, h.big, close.2, he, b]

end Large
end OAI.NumberTheory.Langlands.LatticeModifications.ShellProof

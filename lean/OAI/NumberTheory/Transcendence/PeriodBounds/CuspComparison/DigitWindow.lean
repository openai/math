module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LinearQueries
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CoordinateCost

/-! # A quantitative version of the uniqueness assertion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

local notation "b₀" => Digit.val

/-- Depth-changing scale window. -/
def Window (k : ℝ) (d : ℕ) : Prop :=
  (b₀:ℝ)^d ≤ k ∧ k ≤ (b₀:ℝ)^d * b₀

lemma window_exists {k} (hk : 1 ≤ k) : ∃ d, Window k d := by
  obtain ⟨d,h,g⟩ := exists_nat_pow_near hk (show (1:ℝ) < b₀ by
    exact_mod_cast Digit.prime.one_lt)
  exact ⟨d,h, by simpa only [pow_succ] using g.le⟩

/-- Slack per test, in squared distance. -/
def slack (t : Therm) (D C k : ℝ) :=
  t.width^2 * Real.log b₀ +
    2 * t.width * (√(Real.log k) * (2 * (|C| + 4 * ((D + 1) * 16))))

def error (t : Therm) (D C k : ℝ) :=
  4 * (2 * t.width * √(Real.log k) * C + C^2 + slack t D C k)

namespace Meter.Laws

variable [Arena.Facts] [DigitBand.CropLaw] {A : Arena} [FlagInterpolation A] [Fold A] {m : Meter A}
  {k : ℝ} {toll : ℝ → ℝ} (laws : Laws m k toll)
  {ι : Type} [Finite ι] (t : Therm)
  {B : DigitBand ι} {lead : Unit ↪ ι} {d : ℕ} (wd : Window k d)
  {D : ℝ} (hd : 0 ≤ D) {z : Labels B → ℂ} (g : Direct lead d D (fun _ => z)) {C : ℝ}
include laws wd hd g

lemma sharp
    {a : A (Labels B)} (ha : Lower t.l a) (h : m.Quiet t.u a z 16 C) :
    t.width^2 * Real.log k - slack t D C k ≤ dist a (B.step A t 0) ^ 2 := by
  have b : (1:ℝ) < b₀ := by exact_mod_cast Digit.prime.one_lt
  have hk : 0 < k := (show (0:ℝ) < (b₀:ℝ)^d by positivity).trans_le wd.1
  apply le_trans _ (laws.score hk t hd g ha)
  rw [Nat.card_unique, Nat.cast_one, one_mul, slack, sub_add_eq_sub_sub]
  have := t.width_nonneg
  apply sub_le_sub
  · rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [sub_le_iff_le_add, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log hk wd.2
  · rw [Meter.bill, Fintype.sum_unique]
    have ratio : 16 * ((b₀:ℝ)^d / k) ≤ 16 :=
      mul_le_of_le_one_right (by norm_num) ((div_le_one hk).mpr wd.1)
    have cost : m.fee t.u a (tone z (whistle k (b₀^d))) ≤ |C| := by
      apply le_trans _ (le_abs_self _)
      apply h _ _ (even_wave ..)
      intro q
      exact (norm_whistle hk q).trans (by simpa only [Nat.cast_pow])
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_comm (Real.sqrt _), mul_comm (Real.sqrt _)]
    refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity)
    · gcongr
    · exact Real.sqrt_le_sqrt (Real.log_le_log (by positivity) wd.1)

lemma near
    {a b : A (Labels B)}
    (la : Lower t.l a) (qa : m.Quiet t.u a z 16 C)
    (da : dist a (B.step A t 0) ≤ t.width * √(Real.log k) + C)
    (lb : Lower t.l b) (qb : m.Quiet t.u b z 16 C)
    (db : dist b (B.step A t 0) ≤ t.width * √(Real.log k) + C) :
    dist a b ^ 2 ≤ error t D C k := by
  let mid : I := ⟨1/2, by constructor <;> norm_num⟩
  have qc : m.Quiet t.u (chord a b mid) z 16 C := by
    intro Q _ w sw hw
    have qr := laws.chord_le t.u t.u a b (tone z w) mid
    rw [show (mid:ℝ) = 1/2 by rfl, show (1-1/2)*t.u+1/2*t.u = t.u by ring] at qr
    linarith [qa _ w sw hw, qb _ w sw hw]
  have low := laws.sharp t wd hd g (la.chord lb mid) qc
  have cat := cn a b mid (B.step A t 0)
  rw [dist_comm, dist_comm _ a, dist_comm (B.step ..) b, show (mid:ℝ) = 1/2 by rfl] at cat
  have ha := pow_le_pow_left₀ dist_nonneg da 2
  have hb := pow_le_pow_left₀ dist_nonneg db 2
  have b₁ : (1:ℝ) ≤ b₀ := by exact_mod_cast Digit.prime.one_lt.le
  have sq := Real.sq_sqrt (Real.log_nonneg ((one_le_pow₀ b₁).trans wd.1))
  unfold error
  linear_combination 4 * low + 4 * cat + 2 * ha + 2 * hb + 4 * t.width^2 * sq

end Meter.Laws

lemma error_limit (t : Therm) (D C : ℝ) :
    Tendsto (fun k => error t D C k / Real.log k) atTop (𝓝 0) := by
  let b := 4 * (C^2 + t.width^2 * Real.log b₀)
  let h := 4 * (2 * t.width * C +
    2 * t.width * (2 * (|C| + 4 * ((D + 1) * 16))))
  have l : Tendsto (fun k => b / Real.log k + h / √(Real.log k)) atTop (𝓝 0) := by
    rw [← zero_add (0:ℝ)]
    exact (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))
  apply l.congr'
  filter_upwards [eventually_gt_atTop 1] with k hk
  have := Real.log_pos hk
  rw [show error t D C k = b + h * √(Real.log k) by
      unfold error slack b h; ring,
    add_div]
  congr 1
  field_simp
  rw [Real.sq_sqrt this.le]

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Template.Sector

/-!
# Parameters of a multiplication-chain experiment

Paper 7, Sections K1–K4. Use a single fixed log-band of length W.
We boost the drive by b=H-h in the comparison argument K3, and aim
for pad bonus energy about T*r at output (T slightly less than b).
The small parameter is ε=X^{-200}.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set

/-- Input to the experiment. -/
structure Job where
  X : ℝ
  t : Template X
  ht : t.Good
  m : ℕ
  one : 1 ≤ m
  many : (m : ℝ) ≤ X
  W : ℝ
  wide : 1 / 2 ≤ W
  H : ℝ
  h : ℝ
  h0 : 0 ≤ h
  gap : h < H
  δ : ℝ
  δlo : X⁻¹ ≤ δ * H
  δhi : δ * H ≤ 1

namespace Job

variable (J : Job)

def ε : ℝ := J.X⁻¹ ^ 200
def b : ℝ := J.H - J.h
def T : ℝ := (1 - 10 * J.ε) * J.b
def Q : ℝ := Real.exp J.W

def face := J.t.face
def cone := MT.face J.face
def home := J.t.home
def drive := J.t.drive
def strip := J.t.strip J.m
def anchor := J.strip 0
def V := ω.real J.home
def area := J.V * J.W
def goal := J.area * (J.b + J.δ * J.b^2 - J.X⁻¹ ^ 100 * J.H)

/-- Intended radius shares of a prefix, of the anchor, and of the drive. -/
def share (j : ℕ) := weight J.X j / weight J.X J.m
def α := J.share 0
def β := 1 / weight J.X J.m

def prior := J.h / J.α

/-- Bottom bound on radius of mask supports in the chain task. -/
def bottom := J.α / 4

/-- Negative-log band for all masks. -/
def base := -Real.log (4 * J.Q)
def width := -Real.log J.bottom - J.base

/-- Negative-log band of the whole task, translated to the slot with share c. -/
def band (c : ℝ) := Ioo (-J.W - Real.log c) (-Real.log c)

/-- Negative-log request band at the output. -/
def margin := J.ε * J.W / 8
def target := Ioo (-J.W + J.margin) (-J.margin)

lemma big : Large J.X := J.ht.big
lemma εpos : 0 < J.ε := J.big.ip_pos _
lemma tiny : J.ε ≤ 1 / 1000 := (le_div_iff₀' (by norm_num)).mpr
  (J.big.mul_ip_one le_rfl (by norm_num))

lemma bpos : 0 < J.b := sub_pos.mpr J.gap
lemma b_le : J.b ≤ J.H := sub_le_self _ J.h0
lemma Tpos : 0 < J.T := mul_pos (by linarith [J.tiny]) J.bpos
lemma T_le : J.T ≤ J.b :=
  mul_le_of_le_one_left J.bpos.le (by linarith [J.εpos])
lemma Wpos : 0 < J.W := (by norm_num : (0:ℝ) < 1 / 2).trans_le J.wide
lemma Qpos : 0 < J.Q := Real.exp_pos _
lemma Q_ge : 1 ≤ J.Q := Real.one_le_exp J.Wpos.le
lemma Hpos : 0 < J.H := J.h0.trans_lt J.gap
lemma δpos : 0 < J.δ :=
  pos_of_mul_pos_left (J.big.inv_pos.trans_le J.δlo) J.Hpos.le

lemma margin_pos : 0 < J.margin :=
  div_pos (mul_pos J.εpos J.Wpos) (by norm_num)

lemma strip_last : J.strip J.m = J.home := J.t.strip_last _
lemma cone_sec : Sector J.face J.cone := sector_face _
lemma home_sec : Sector J.face J.home := J.ht.sector_home
lemma drive_sec : Sector J.face J.drive := J.ht.sector_drive
lemma strip_sec {j : ℕ} (hj : j ≤ J.m) : Sector J.face (J.strip j) :=
  J.ht.sector_strip J.many hj
lemma anchor_sec : Sector J.face J.anchor := J.strip_sec (Nat.zero_le _)
lemma Vpos : 0 < J.V := J.ht.mass_pos
lemma area_pos : 0 < J.area := mul_pos J.Vpos J.Wpos

lemma share_pos (j : ℕ) : 0 < J.share j :=
  div_pos (J.big.weight_pos _) (J.big.weight_pos _)
lemma share_mono : Monotone J.share :=
  fun _ _ h => div_le_div_of_nonneg_right (weight_mono h) (J.big.weight_pos _).le
lemma share_last : J.share J.m = 1 := div_self (J.big.weight_pos _).ne'
lemma share_le {j : ℕ} (hj : j ≤ J.m) : J.share j ≤ 1 :=
  (J.share_mono hj).trans_eq J.share_last
lemma αeq : J.α = ratio J.X / weight J.X J.m := by rw [α,share,weight_zero]
lemma αpos : 0 < J.α := J.share_pos _
lemma βpos : 0 < J.β := one_div_pos.mpr (J.big.weight_pos _)
lemma βle : J.β ≤ 1 := one_div_le_one_div_of_le zero_lt_one (J.big.weight_lower J.one)
  |>.trans_eq (div_one _)
lemma α_share (j : ℕ) : J.α ≤ J.share j := J.share_mono (Nat.zero_le j)
lemma αβ : J.α ≤ J.β := by
  rw [J.αeq]
  exact div_le_div_of_nonneg_right (J.big.ip_one _) (J.big.weight_pos _).le
lemma αle : J.α ≤ 1 := J.αβ.trans J.βle
lemma α_small : J.α ≤ J.ε ^ 6 := by
  rw [J.αeq,ε,← pow_mul]
  exact div_le_self J.big.ratio_pos.le (J.big.weight_lower J.one)
lemma share_eq (j : ℕ) : J.share j = J.α + j * J.β := by
  rw [J.αeq,β,← mul_div_assoc,mul_one,← add_div,add_comm]
  rfl
lemma share_step (j : ℕ) : J.share (j+1) = J.share j + J.β := by
  rw [J.share_eq,J.share_eq,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]

lemma prior_nonneg : 0 ≤ J.prior := div_nonneg J.h0 J.αpos.le
lemma bottom_pos : 0 < J.bottom := div_pos J.αpos (by norm_num)
lemma bottom_le : J.bottom ≤ J.α := div_le_self J.αpos.le (by norm_num)

variable {c y : ℝ}

lemma band_mem (hc : 0 < c) :
    y ∈ J.band c ↔ c < Real.exp (-y) ∧ Real.exp (-y) < c * J.Q := by
  rw [← Real.log_lt_iff_lt_exp hc,← Real.lt_log_iff_exp_lt (mul_pos hc J.Qpos),
    Real.log_mul hc.ne' J.Qpos.ne',Q, Real.log_exp]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

lemma band_segment (hc : J.α ≤ c) (hc' : c ≤ 1) (h : y ∈ J.band c) :
    Real.exp (-y) ∈ Icc J.α J.Q :=
  have hr := (J.band_mem (J.αpos.trans_le hc)).mp h
  ⟨hc.trans hr.1.le, hr.2.le.trans (mul_le_of_le_one_left J.Qpos.le hc')⟩

lemma band_length (c : ℝ) : volume.real (J.band c) = J.W := by
  rw [band,Measure.real,Real.volume_Ioo]
  ring_nf
  exact ENNReal.toReal_ofReal J.Wpos.le

lemma target_band : J.target ⊆ J.band 1 :=
  Ioo_subset_Ioo (by simp [J.margin_pos.le]) (by simp [J.margin_pos.le])

lemma width_ge : J.W ≤ J.width := by
  rw [width,base,Q, Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
  linarith [Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num),
    Real.log_nonpos J.bottom_pos.le (J.bottom_le.trans J.αle)]

end Job
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain

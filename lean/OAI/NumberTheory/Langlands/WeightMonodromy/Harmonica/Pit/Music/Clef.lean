module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Pit
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Shifts of scale
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real _root_.Filter

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT _root_.NumberField ArithmeticGeometry.Langlands.Word RankMotion

namespace Pit

open ArithmeticGeometry.Langlands

set_option autoImplicit false

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {c : Codec E K} {R : Rows (AbsGal ℚ) K}

namespace Music

variable {m : ℕ} {H α μ d T q l S : ℝ} (g : Music c R m H α μ d T q l S)
include g


public lemma time : 10000 ≤ S ∧ S^40 ≤ q ∧ q ≤ T := ⟨g.slow,g.early,g.late⟩

public lemma day : 1 ≤ q := by tropical [g.time]
public lemma year : 1 ≤ T := g.day.trans g.late
public lemma height' : 2 ≤ H := by linarith [g.high, abs_nonneg α]

public lemma ballast : (T^40)^(m+1) ≤ X q := by
  have := g.year
  rw [X, ← log_le_iff_le_exp (by positivity),log_pow,log_pow]
  push_cast
  linarith [g.gap,g.day]

public lemma dawn : T^40 ≤ X q :=
  (le_self_pow₀ (one_le_pow₀ g.year) (Nat.succ_ne_zero m)).trans g.ballast

public lemma range :
    T^40 ≤ X q ∧ (X q)^200 ≤ Z T l ∧ (Z T l)^2 ≤ Y T ∧ (Y T)^2 ≤ W H T := by
  refine ⟨g.dawn,?_,?_,?_⟩
  · rw [X,Z,← exp_nat_mul,exp_le_exp]; push_cast; linarith [g.ball]
  · rw [Z,Y,← exp_nat_mul,exp_le_exp]; push_cast; linarith [g.low]
  · rw [W,Y,← exp_nat_mul,exp_le_exp]
    push_cast
    gcongr
    · linarith [g.year]
    · exact g.height'

public lemma crowd : (X q)^2 ≤ N q ∧ (N q:ℝ) ≤ 2 * (X q)^2 := ceil (by tropical [g.day,g.late,g.dawn])

public lemma number : 0 < N q := by
  exact_mod_cast (show (0:ℝ) < N q by tropical [g.year,g.dawn,g.crowd])

public lemma crowd' : q ≤ log (N q) ∧ log (N q) ≤ 2*q := by
  have h := g.crowd
  rw [sqX] at h
  have p : (0:ℝ) < N q := (exp_pos _).trans_le h.1
  refine ⟨(le_log_iff_exp_le p).mpr h.1, (log_le_iff_le_exp p).mpr (h.2.trans ?_)⟩
  rw [two_mul q,exp_add]
  gcongr
  linarith [g.day, add_one_le_exp q]

public lemma rate : 0 < r q ∧ r q ≤ q⁻¹ := by
  have := g.day
  have := g.crowd'.1
  unfold r
  constructor
  · apply inv_pos.mpr; linarith
  · gcongr; linarith

public lemma brief :
    J c H * q ≤ box c H q ∧ (box c H q:ℝ) ≤ 2*(J c H * q) :=
  ceil (one_le_mul_of_one_le_of_one_le (Jone ..) g.day)

public lemma long :
    J c H * T ≤ box c H T ∧ (box c H T:ℝ) ≤ 2*(J c H * T) :=
  ceil (one_le_mul_of_one_le_of_one_le (Jone ..) g.year)

omit g in
public lemma depth_log (c : Codec E K) (H : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    400*H*t ≤ box c H t * log c.base := by
  rw [← div_le_iff₀ (log_pos c.one_lt_base), mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right (show _ ≤ J c H from le_max_right ..) ht).trans
    (Nat.le_ceil _)

public lemma clearance : (W H T)^20 ≤ c.base ^ box c H T := by
  have hp : 0 < H*T := by have := g.height'; have := g.year; positivity
  rw [W,← exp_nat_mul,← le_log_iff_exp_le (pow_pos (zero_lt_one.trans c.one_lt_base) _),log_pow]
  apply le_trans _ (depth_log _ _ (by linarith [g.year]))
  push_cast
  linarith

public lemma span : 0 ≤ arc m μ := by
  have := g.halo
  unfold arc spanHalf
  positivity

omit g in
public lemma far_id :
    farError T q l = (X q)^40 / Z T l := by
  rw [farError,X,Z,← exp_nat_mul,← exp_sub]
  push_cast; congr 1; ring

public lemma steps :
    (Y T)^2 ≤ (rhythm H T q l).steps ∧ ((rhythm H T q l).steps:ℝ) ≤ 2*(Y T)^2 :=
  ceil (by tropical [g.time,g.range])

end Music

end Pit
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

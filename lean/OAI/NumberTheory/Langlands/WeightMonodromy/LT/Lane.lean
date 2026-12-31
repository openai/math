module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Tape
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Gain
public import OAI.NumberTheory.Langlands.Tile.Cross
public import OAI.ArithmeticGeometry.Langlands.Codec.Carries
import OAI.ArithmeticGeometry.Langlands.Word.Card

/-!
# Crossings

Error allowances in log-size units (i.e. before multiplying by rate).
A lane couples an erased column with a suffix glance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands Combinatorics.Langlands SetTheory.Langlands

open Word Real

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]

variable (c : Codec E K) (R : Rows G K) {a b n : ℕ}

/-- Cost for digits and carries at depth n. -/
def bitsFee (n : ℕ) : ℝ :=
  1 + log (1 + width R n) + log (resChar K).val + 2 * log c.carry

def laneFee (C : ℝ) (a n : ℕ) : ℝ :=
  C * (bitsFee c R n + √(bitsFee c R n * (a * bps K)))

/-- Sharper allowance for cheap values, with numerator
budget augmented in proportion to the depth difference. -/
def goodFee (L : ℝ) : ℝ :=
  Module.finrank ℚ E * (log (8 * c.C + 1) + L) + 2 * log c.carry

def defaultFee (a : ℕ) : ℝ := a * bps K + log c.carry

lemma goodFee_nonneg {L} (hL : 0 ≤ L) : 0 ≤ goodFee c L := by
  have : 0 ≤ log (8 * c.C + 1) := log_nonneg (by linarith [c.C_pos])
  have := log_nat_nonneg c.carry
  unfold goodFee
  positivity

lemma defaultFee_nonneg (a) : 0 ≤ defaultFee c a :=
  add_nonneg (mul_nonneg (by positivity) bps_pos.le) (log_nat_nonneg _)

lemma loss_budget (ha : a ≤ n) :
    (Tile.word c ha).loss ≤ log c.carry := by
  apply log_nat_mono
  refine le_trans (Set.ncard_le_ncard ?_) (Few.ncard_le (c.fewAdd_shift a n))
  rintro _ ⟨x, y, rfl⟩
  exact ⟨(x, y), rfl⟩

private lemma bits_digit (n) :
    digitLoss (Tape R n) + 2 * log c.carry ≤ bitsFee c R n := by
  unfold digitLoss matchLoss bitsFee
  rw [log_tape]
  gcongr 2
  apply log_nat_mono
  apply digitMax_le (resChar K).prop.pos
  intro p hp hd
  rw [Tape, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Word K n), Word.card] at hd
  exact Nat.le_of_dvd (resChar K).prop.pos
    (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hd)))

lemma laneFee_nonneg {C} (hC : 0 ≤ C) (a n) : 0 ≤ laneFee c R C a n :=
  mul_nonneg hC (add_nonneg
    ((add_nonneg ((one_le_digitLoss _).trans' zero_le_one)
      (mul_nonneg (by norm_num) (log_nat_nonneg _))).trans (bits_digit c R n))
    (sqrt_nonneg _))

lemma cheap_gain (ha : a ≤ n) (hb : b ≤ n) {L} (hL : 0 ≤ L) {w : Word K n}
    (h : CheapWord c w L (L + (b-a:ℝ) * log c.base)) :
    (Tile.word c ha).gain (Tile.word c hb) w ≤ goodFee c L :=
  (h.gain ha hb hL).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (loss_budget c hb) (by norm_num)))

lemma default_gain (ha : a ≤ n) (hb : b ≤ n) (w : Word K n) :
    (Tile.word c ha).gain (Tile.word c hb) w ≤ defaultFee c a := by
  rw [Tile.gain_eq, sub_le_iff_le_add]
  refine (logSize_add_le ..).trans (add_le_add ?_ le_rfl)
  unfold defaultFee
  rw [← log_word]
  exact (logSize_image_le _ _ (Set.toFinite _)).trans
    ((Tile.patch_vol_le _).trans (add_le_add le_rfl (loss_budget c ha)))

universe u
variable {X : Type u} [MetricSpace X] [Zero X] [CAT0Cone X]
    {C : ℝ} (hC : 0 ≤ C) (cross : Tile.Cross.{u} C)

include hC cross

theorem lane (ha : a ≤ n) (hb : b ≤ n) (g h : G)
    (B : Book (Tape R n) X) (sp : B.Sparse) :
    |pairing (B (erase c R ha g).negPoint) (B (glance c R hb h).point) +
      B.rate * (Tile.word c ha).gain (Tile.word c hb) (red n (R.coeff (h * g⁻¹)))| ≤
    B.rate * laneFee c R C a n := by
  have t := cross B (Tile.word c ha) (Tile.word c hb) sp
    ((col_prim R g).map _) (row_prim R h)
  simp only [R.dot_red, Nat.card_unique, Nat.cast_one, one_mul, mul_one, log_word] at t
  apply t.trans
  rw [laneFee, mul_comm C B.rate, mul_assoc]
  have := B.rate_nonneg
  have := bps_pos (K := K)
  have fees : digitLoss (Tape R n) + ((Tile.word c ha).loss + (Tile.word c hb).loss) ≤
      bitsFee c R n :=
    (show _ ≤ digitLoss (Tape R n) + 2 * log c.carry by
      rw [two_mul]; exact add_le_add le_rfl (add_le_add (loss_budget ..) (loss_budget ..))).trans
      (bits_digit c R n)
  gcongr

end OAI.NumberTheory.Langlands.WeightMonodromy.LT

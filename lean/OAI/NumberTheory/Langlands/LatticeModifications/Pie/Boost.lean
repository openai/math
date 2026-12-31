module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Control

/-!
# Per-starter wage amplification

Hasse budgets quote normalized prices; engine-meter widths price a
whole starter, yielding this amplification in insertion fees.
Same factor as unary helper load.

We also bound tape losses and truncated billing tails from an upper
bound on the normalized price.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pie

open Hasse MeterTree Engine

def boost (b : ℕ) (q : ℝ) : ℝ :=
  (q - 1) / (q - (2*b+1))

def Big (b : ℕ) (q : ℝ) : Prop := 2 * (2*b+1:ℝ) ≤ q

namespace Big

variable {b : ℕ} {q : ℝ}

lemma mk (h : 10 * (2*b+1:ℝ) ≤ √q) (hq : 0 ≤ q) : Big b q := by
  unfold Big
  nlinarith [Real.sq_sqrt hq]

variable (h : Big b q)
include h

lemma gap : 0 < q - (2*b+1) := by unfold Big at *; linarith
lemma large : 0 < q - 1 := by linarith [h.gap]
lemma one : 1 ≤ q := (sub_pos.mp h.large).le
lemma pos : 0 < q := zero_lt_one.trans_le h.one

lemma boost_one : 1 ≤ boost b q := (one_le_div h.gap).mpr (by linarith)
lemma boost_pos : 0 < boost b q := zero_lt_one.trans_le h.boost_one

lemma unary : load b q false true = boost b q := by
  simp [load, card_lane, boost]
  field_simp [h.gap.ne']
  ring

lemma pair : load b q true true = boost b q * (1 + 2*b/(q-1)) := by
  simp [load, card_lane, boost]
  field_simp [h.gap.ne', h.large.ne']
  ring


variable {n : ℕ} {s : Sig b n} (B : s.Budget q)

lemma gain : boost b q * B.normal = B.gain ⊤ := by
  rw [boost, Sig.Budget.normal]
  field_simp [h.gap.ne', h.large.ne']

lemma normal_nonneg : 0 ≤ B.normal :=
  mul_nonneg (div_nonneg h.gap.le h.large.le) (B.nonneg _)

lemma loss_cap {E heat : ℝ} (hE : 0 ≤ E)
    (low : (10 * E * q^n * boost b q) * B.normal ≤ heat)
    (i j) : E * B.fee i j ≤ heat / 10 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10)]
  apply le_trans _ low
  rw [mul_comm _ (10:ℝ), mul_assoc, h.gain, mul_assoc, mul_assoc]
  gcongr
  exact (B.fee_le h.pos.le _ _).trans (B.gain_le h.one _)

lemma tally_cap {heat : ℝ} (low : (q^n * boost b q) * B.normal ≤ heat) (m : ℕ) :
    |boost b q * B.normal - MeterTree.tally q m (Tape.write s B.fee)| ≤
      2⁻¹ ^ m * heat := by
  rw [mul_assoc, h.gain] at low
  obtain ⟨l,u⟩ := tally_error s q h.pos.le B.fee B.gain B.recurs
    B.nonneg (fun i => (B.gain_le h.one i).trans low) m
  rw [h.gain, abs_of_nonneg l]
  have : q⁻¹ * (2*b+1) ≤ 2⁻¹ := by
    rw [inv_mul_le_iff₀ h.pos]
    unfold Big at h
    linarith
  have hq := h.pos
  exact u.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) this _)
    ((mul_nonneg (by positivity) (B.nonneg _)).trans low))

end Big
end OAI.NumberTheory.Langlands.LatticeModifications.Pie

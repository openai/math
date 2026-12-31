module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow.Regime.Param
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Bits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow
open Real Filter Compression EN ArithmeticIntersections.Meters
set_option autoImplicit false

abbrev bits (α : Type) := log (Nat.card α)

lemma bits_prod {α β : Type} [Finite α] [Finite β] [Nonempty α] [Nonempty β] :
    bits (α × β) = bits α + bits β := by
  rw [bits,Nat.card_prod,Nat.cast_mul,log_mul] <;> exact_mod_cast Nat.card_pos.ne'

def Binary (α : Type) : Prop := ∃ n : ℕ, Nat.card α = 2 ^ n

namespace Binary

variable {α β : Type}

lemma prod (ha : Binary α) (hb : Binary β) : Binary (α × β) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨a+b, by rw [Nat.card_prod,ha,hb,pow_add]⟩

lemma left (ha : Binary α) (hb : Binary β) (h : bits β ≤ bits α) :
    ∃ P : Lab finiteKit, Nat.card α = Nat.card β * Nat.card P := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  unfold bits at h
  rw [ha,hb,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,log_pow,log_pow] at h
  have hle : b ≤ a := by exact_mod_cast le_of_mul_le_mul_right h (log_pos (by norm_num))
  refine ⟨Lab.ofFinite (Fin (2^(a-b))),?_⟩
  change _ = _ * Nat.card (Fin _)
  rw [Nat.card_fin,ha,hb,← pow_add,Nat.add_sub_of_le hle]

lemma sample (t : Tuner) (ι : Type) [Fintype ι] (L : ℝ) :
    Binary (Ink.Sample.label t ι L) := ⟨_,Nat.card_fin _⟩

end Binary

namespace Regime

variable {ι : Type} [Fintype ι] (q : Regime ι)

lemma nBitsLow : q.m.lg ^ 20 ≤ bits q.N :=
  le_trans (le_mul_of_one_le_left (by positivity) q.W.one_le)
    ((le_log_iff_exp_le (by exact_mod_cast Nat.card_pos)).mpr (Ink.Sample.big ..))

lemma nBits : bits q.N ≤ q.m.lg ^ 21 :=
  (Ink.Sample.size _ _ _ q.Zbig).trans (by
    growth unfold [Z] [q.compact,q.brash,q.big,q.tiny])

lemma cBits : bits q.C ≤ q.s ^ 2 :=
  (Ink.size _ _ q.big.1.le).trans (by growth [q.compact,q.big])

lemma srcBitsExact : bits q.FinLab = log 2 + q.m.bits * log 2 := by
  change bits (Bool × Fin _) = _
  rw [bits_prod]
  simp [bits, log_pow]

lemma srcBits : bits q.FinLab ≤ q.m.lg ^ 201 := by
  rw [q.srcBitsExact]
  have h : q.m.bits < q.m.lg ^ 200 + 1 := Nat.ceil_lt_add_one (by positivity)
  growth [h,q.brash]

lemma srcBitsLow' : q.m.lg ^ 199 ≤ q.m.bits * log 2 := by
  have h : q.m.lg ^ 200 ≤ q.m.bits := Nat.le_ceil _
  growth [h,q.brash,Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

lemma srcBitsLow : q.m.lg ^ 199 ≤ bits q.FinLab :=
  q.srcBitsLow'.trans (by rw [q.srcBitsExact]; linarith [log_pos (by norm_num : (1:ℝ) < 2)])

lemma fits : q.t.Fits q.m ι := by
  unfold Tuner.Fits
  rw [← le_log_iff_exp_le (by positivity),log_pow]
  exact le_trans (by growth [q.brash,q.big,q.tiny,q.compact]) q.srcBitsLow'

lemma srcBinary : Binary q.FinLab :=
  Binary.prod ⟨1, by simp⟩ ⟨_,Nat.card_fin _⟩

lemma room :
    ∃ P : Lab finiteKit, Nat.card (q.N × P) = Nat.card q.FinLab ∧
      exp (q.W.C * q.Z) ≤ Nat.card P ∧ bits P ≤ q.m.lg ^ 201 := by
  have h : bits q.N ≤ bits q.FinLab := q.nBits.trans
    (le_trans (by growth [q.brash]) q.srcBitsLow)
  obtain ⟨P,hP⟩ := q.srcBinary.left (Binary.sample ..) h
  rw [← Nat.card_prod] at hP
  have he : bits q.N + bits P = bits q.FinLab := by rw [← bits_prod,bits,bits,hP]
  refine ⟨P,hP.symm,(le_log_iff_exp_le (by exact_mod_cast Nat.card_pos)).mp ?_,?_⟩
  · change _ ≤ bits P
    growth unfold [Z] [he,q.nBits,q.srcBitsLow,q.brash,q.big,q.tiny,q.compact]
  · linarith [q.srcBits,q.nBitsLow, show (0:ℝ) ≤ q.m.lg ^ 20 by positivity]

end Regime

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow

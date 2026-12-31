module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCallFn
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSOps

/-!
# Constant and clipped scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS

def cash (a : ℝ) : BS A := ⟨Score.constant a, by simp⟩

def clip (F : BS A) (a b : ℝ) := (F ⊓ cash b) ⊔ cash a

variable (F : BS A) (a b : ℝ)

@[simp] lemma cash_s : (cash (A := A) a).s = Score.constant a := rfl
lemma clip_s : (F.clip a b).s = F.s.clip a b := rfl

@[simp] lemma cash_zero : (cash 0 : BS A) = 0 := rfl

lemma add_cash : F + cash a = F.addConst a := ext (Score.addConst_eq_add ..).symm

lemma zero_addConst : (0 : BS A).addConst a = cash a := by rw [← add_cash, zero_add]

lemma cash_addConst : (cash (A := A) a).addConst b = cash (a+b) := by
  rw [← zero_addConst, addConst_addConst, zero_addConst]

lemma mean_cash : (cash (A := A) a).mean = a := by
  rw [← zero_addConst, mean_addConst, mean_zero, zero_add]

instance : AddLeftMono (BS A) :=
  ⟨fun F _ _ h => show F.s + _ ≤ F.s + _ from add_le_add le_rfl h⟩

instance : AddRightMono (BS A) :=
  ⟨fun F _ _ h => show _ + F.s ≤ _ + F.s from add_le_add h le_rfl⟩

variable {F a b}

lemma cash_mono (h : a ≤ b) : cash a ≤ (cash b : BS A) := by
  rw [le_def]; intro t
  simp only [cash_s, Score.ge_constant]
  split
  · rw [ite_eq_left (by linarith : t ≤ b)]
  · exact bot_le

lemma cash_le_cash : cash a ≤ (cash b : BS A) ↔ a ≤ b :=
  ⟨fun h => by simpa only [mean_cash] using mean_mono h, cash_mono⟩

lemma addConst_le {G : BS A} (h : F ≤ G) (k : a ≤ b) :
    F.addConst a ≤ G.addConst b := by
  rw [← add_cash, ← add_cash]; exact add_le_add h (cash_mono k)

lemma cash_scale (h : 0 ≤ b) : (cash (A := A) a).scale b = cash (b*a) := by
  rw [← zero_addConst, scale_addConst _ h, zero_scale, zero_addConst]

lemma range_iff : F.s.InRange a b ↔ cash a ≤ F ∧ F ≤ cash b := Iff.rfl

lemma range_clip (h : a ≤ b) : (F.clip a b).s.InRange a b :=
  Score.inRange_clip _ h

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

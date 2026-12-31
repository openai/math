module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCallFn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSOps

import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Vertical shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS

variable (F G : BS A)

@[simp] lemma addConst_zero : F.addConst 0 = F := ext F.s.addConst_zero

lemma addConst_addConst (a b : ℝ) : (F.addConst a).addConst b = F.addConst (a+b) :=
  ext (F.s.addConst_addConst ..)

lemma ge_addConst (a t : ℝ) :
    (F.addConst a).s.ge t = F.s.ge (t-a) :=
  Score.ge_addConst ..

lemma sup_addConst (a : ℝ) :
    (F ⊔ G).addConst a = F.addConst a ⊔ G.addConst a := by
  apply ext; ext t : 2; simp [sup_s]

lemma add_addConst (a : ℝ) : F + G.addConst a = (F + G).addConst a :=
  ext (F.s.add_addConst G.s a)

lemma addConst_add (a : ℝ) : F.addConst a + G = (F + G).addConst a := by
  rw [add_comm, add_addConst, add_comm]

lemma scale_addConst {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    (F.addConst a).scale r = (F.scale r).addConst (r*a) := by
  rcases hr.eq_or_lt with h|h
  · subst r; simp
  apply ext; ext t : 2
  simp only [scale_s, addConst_s, Score.ge_scale _ h, Score.ge_addConst]
  congr 1
  field_simp

lemma mix_addConst {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (a : ℝ) :
    (F.addConst a).mix (G.addConst a) t = (F.mix G t).addConst a := by
  rw [mix, scale_addConst _ (sub_nonneg.mpr ht.2), scale_addConst _ ht.1, add_addConst,
    addConst_add, addConst_addConst, ← add_mul, sub_add_cancel, one_mul]
  rfl

lemma sup_scale {r : ℝ} (hr : 0 ≤ r) :
    (F ⊔ G).scale r = F.scale r ⊔ G.scale r := by
  rcases hr.eq_or_lt with h|h
  · subst r; simp
  apply ext; ext t : 2
  simp only [sup_s, scale_s, Score.ge_scale _ h, Score.ge_sup]

variable {F G}

lemma scale_le (h : F ≤ G) (r : ℝ) : F.scale r ≤ G.scale r :=
  Score.scale_mono h r

lemma mix_le {H K : BS A} (h : F ≤ G) (k : H ≤ K) (t : ℝ) :
    F.mix H t ≤ G.mix K t :=
  by
    rw [mix, mix, le_def, add_s, add_s]
    exact add_le_add (scale_le h _) (scale_le k _)

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

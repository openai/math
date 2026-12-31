module

public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-! Central shifts along the negative time direction. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TimeGroup

variable {G : Type*}

/-- `τ_n = (-n, 1)`. -/
def tauBack [One G] (n : ℝ) : TimeGroup G := (Multiplicative.ofAdd (-n), 1)

@[simp] lemma tauBack_fst [One G] (n : ℝ) :
    (tauBack (G := G) n).1 = Multiplicative.ofAdd (-n) := rfl

@[simp] lemma tauBack_snd [One G] (n : ℝ) :
    (tauBack (G := G) n).2 = 1 := rfl

lemma scale_tauBack [One G] (n : ℝ) :
    scale (tauBack (G := G) n) = Real.exp (-n) := rfl

lemma commute_tauBack [MulOneClass G] (x : TimeGroup G) (n : ℝ) :
    Commute x (tauBack n) := Prod.ext (mul_comm ..) (by simp)

@[simp] lemma tauBack_zero [One G] : tauBack (G := G) 0 = 1 :=
  Prod.ext (by simp) rfl

lemma tauBack_add [MulOneClass G] (n m : ℝ) :
    tauBack (G := G) (n + m) = tauBack n * tauBack m :=
  Prod.ext (congrArg Multiplicative.ofAdd (neg_add n m)) (by simp)

@[simp] lemma tauBack_neg [Group G] (n : ℝ) :
    tauBack (G := G) (-n) = (tauBack n)⁻¹ :=
  Prod.ext rfl (inv_one.symm)

end OAI.NumberTheory.Langlands.TimeGroup

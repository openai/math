module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS
import OAI.NumberTheory.Langlands.ScoreTensorGrid
public import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Algebra on bounded scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS

instance : AddCommMagma (BS A) where
  add_comm F G := ext (add_comm F.s G.s)

instance : AddZeroClass (BS A) where
  add_zero F := ext (add_zero F.s)
  zero_add F := ext (zero_add F.s)

variable (F G : BS A)

@[simp] lemma scale_zero : F.scale 0 = 0 := ext F.s.scale_zero
@[simp] lemma scale_one : F.scale 1 = F := ext F.s.scale_one
@[simp] lemma zero_scale (r : ℝ) : (0 : BS A).scale r = 0 := ext (Score.zero_scale r)

lemma scale_add {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    F.scale (r+t) = F.scale r + F.scale t :=
  ext (F.s.scale_add hr ht)

lemma add_scale (r : ℝ) : (F+G).scale r = F.scale r + G.scale r :=
  ext (F.s.add_scale G.s r)

lemma scale_scale {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (F.scale r).scale t = F.scale (t*r) :=
  ext (F.s.scale_scale hr ht)

lemma mix_self {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    F.mix F t = F := by
  rw [mix, ← scale_add _ (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, scale_one]

@[simp] lemma mid_self : F.mid F = F := F.mix_self (by constructor <;> norm_num)

@[simp] lemma mix_zero : F.mix G 0 = F := by simp [mix]
@[simp] lemma mix_one : F.mix G 1 = G := by simp [mix]
@[simp] lemma mix_zero_zero (t : ℝ) : (0 : BS A).mix 0 t = 0 := by simp [mix]

lemma mid_eq : F.mid G = (F + G).scale (1/2) := by
  rw [mid, mix, add_scale, show (1 - 1/2 : ℝ) = 1/2 by norm_num]

lemma scale_comm (r t : ℝ) :
    (F.scale r).scale t = (F.scale t).scale r := by
  apply ext
  simp only [scale_s]
  rw [← Score.scale_max_zero F.s r, ← Score.scale_max_zero F.s t,
    ← Score.scale_max_zero _ t, ← Score.scale_max_zero _ r]
  simp only [Score.scale_scale _ (le_max_right ..) (le_max_right ..), mul_comm]

lemma mix_scale (t r : ℝ) :
    (F.mix G t).scale r = (F.scale r).mix (G.scale r) t := by
  rw [mix, add_scale, scale_comm, scale_comm G]
  rfl

variable [NeutralTensor R] (H K : BS B)

lemma tensor_zero_s (B : Reg R) :
    (F ⊗ₛ (0 : BS B)).s = F.s.cyl B.b.gen :=
  IndepPair.tensor_zero ..

lemma zero_tensor_s (A : Reg R) :
    ((0 : BS A) ⊗ₛ H).s = H.s.lcyl A.b.gen :=
  IndepPair.zero_tensor ..

@[simp] lemma tensor_zero_zero :
    (0 : BS A) ⊗ₛ (0 : BS B) = 0 := by
  apply ext; rw [tensor_zero_s]; exact RankHom.mapScore_zero _

lemma add_tensor : (F + G) ⊗ₛ (H + K) = (F ⊗ₛ H) + (G ⊗ₛ K) :=
  by
    apply ext
    simp only [tensor_s, add_s, Score.tensor, IndepPair.tensor_add]

lemma tensor_scale (r : ℝ) : (F ⊗ₛ H).scale r = F.scale r ⊗ₛ H.scale r :=
  by
    apply ext
    simp only [tensor_s, scale_s, Score.tensor, IndepPair.tensor_scale]

lemma tensor_split : F ⊗ₛ H = F ⊗ₛ (0 : BS B) + (0 : BS A) ⊗ₛ H := by
  rw [← add_tensor, add_zero, zero_add]

lemma tensor_mix (t : ℝ) :
    (F ⊗ₛ H).mix (G ⊗ₛ K) t = F.mix G t ⊗ₛ H.mix K t := by
  rw [mix, tensor_scale, tensor_scale, ← add_tensor]
  rfl

lemma tensor_mid : (F ⊗ₛ H).mid (G ⊗ₛ K) = F.mid G ⊗ₛ H.mid K :=
  tensor_mix ..

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

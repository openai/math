module

import OAI.NumberTheory.Langlands.Sb.SbPairTensor

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chorus
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSFree

/-!
# Tugging and survival
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

omit [NeutralTensor R] in
lemma nrk_mono {E : R.Bundle} {x y : E.Cut} (h : x ≤ y) : nrk x ≤ nrk y :=
  div_le_div_of_nonneg_right (rk_mono h) (rk_nonneg _)

namespace BS
omit [NeutralTensor R]

lemma sur_nonneg (F : BS W) (t) : 0 ≤ F.sur t :=
  div_nonneg (rk_nonneg _) (rk_nonneg _)

lemma sur_le (F : BS W) (t) : F.sur t ≤ 1 :=
  div_le_one_of_le₀ (rk_mono le_top) (rk_nonneg _)

lemma sur_antitone (F : BS W) : Antitone F.sur :=
  fun _ _ h => nrk_mono (F.s.ge_antitone h)

lemma sur_mono {F G : BS W} (h : F ≤ G) (t) : F.sur t ≤ G.sur t :=
  nrk_mono (h t)

lemma sur_zero_tensor [NeutralTensor R] (F : BS W) (X : Reg R) (t) :
    ((0 : BS X) ⊗ₛ F).sur t = F.sur t := by
  unfold sur nrk
  rw [ge_zero_tensor, Sb.rk_tensor, X.rk_top, (X ⊗ᵣ W).rk_top, W.rk_top, Reg.rank_tensor,
    mul_div_mul_left _ _ X.pos.ne']

end BS

namespace Dial

variable (d : Dial T G U W) (F : BS W) (p : Leaf T A X) (t : A → G)

/-- Shift on p's alphabet. -/
abbrev slide := d.tug F p t 0

lemma slide_sur (r) : (d.slide F p t).sur r = F.sur r :=
  (sur_mv ..).trans (sur_zero_tensor ..)

lemma slide_ge (r) : (d.slide F p t).s.ge r = d.swipe (F.s.ge r) p t := by
  unfold swipe
  rw [← ge_zero_tensor]
  rfl
end Dial

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

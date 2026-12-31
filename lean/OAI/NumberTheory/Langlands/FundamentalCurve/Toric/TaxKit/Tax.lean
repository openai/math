module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExactJoin

/-!
# Interface for lifting taxes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]

variable [NeutralTensor R]

structure TaxKit (v : R.Place) (T : ℝ) : Prop where
  lip {A : Reg R} (F G : BS A) : F.tax v T - G.tax v T ≤ F.d₁ G
  mv {A B : Reg R} (F : BS A) (e : Link A B) : (F.mv e).tax v T = F.tax v T
  pad {A : Reg R} (F : BS A) (B : Reg R) :
    ((0 : BS B) ⊗ₛ F).tax v T = F.tax v T
  ind {A : Reg R} (X : A.Cut) :
    (BS.ind X).tax v T = dueMin v T A.b (sp v T A.b X) / (T * A.b.rank)
  free {A : Reg R} {F : BS A} : F.Free → F.tax v T = 0
  scale {A : Reg R} (F : BS A) {r : ℝ} : 0 ≤ r → (F.scale r).tax v T = r * F.tax v T
  add {A : Reg R} {F G : BS A} : Joint v T A.b F.s G.s →
    (F+G).tax v T ≤ F.tax v T + G.tax v T

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

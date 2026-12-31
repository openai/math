module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Press
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric

/-!
# Leaf metric units
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link Real
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {A B C D : Type} {X Y Z W : Reg R}

omit [Coherent R] in
lemma Leaf.rk_top (p : Leaf T A X) : rk (⊤ : X.Cut) = 1 :=
  X.rk_top.trans p.rank

lemma Leaf.d_eq (p : Leaf T A X) (F G : BS X) : F.d G = F.s.d2 G.s := by
  rw [BS.d, Score.nd2, p.rk_top, sqrt_one, div_one]

lemma Leaf.mean_eq (p : Leaf T A X) (F : BS X) : F.mean = F.s.mean := by
  rw [BS.mean, Score.nmean, p.rk_top, div_one]

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

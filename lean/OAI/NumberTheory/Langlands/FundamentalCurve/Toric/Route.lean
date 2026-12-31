module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove

/-!
# Commuting moves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

lemma BS.mv_congr (F : BS A) {e f : Link A B} (h : e = f) :
    F.mv e = F.mv f := by rw [h]

lemma BS.mv_id (F : BS A) {e : Link A A} (h : e = Link.refl A) :
    F.mv e = F := by rw [h, mv_refl]

namespace Reg

/-- Compare paths of `BS.mv` via `cable`. -/
scoped macro "routing" : tactic =>
  `(tactic| (
    try simp only [← BS.mv_seq]
    all_goals
      first
      | apply BS.mv_congr; cable
      | apply BS.mv_id; cable
      | symm; apply BS.mv_id; cable))

end Reg


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

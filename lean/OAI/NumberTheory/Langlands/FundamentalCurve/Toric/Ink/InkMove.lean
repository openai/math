module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.InkUtils

/-!
# Reading norm and recoding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open ArithmeticIntersections Arith Real
open scoped Ac Reg
variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {A B : Type} [Finite A] [Finite B] [Nonempty A] [Nonempty B]
variable {X : Reg R}

namespace Ink
variable (i : Ink T) [i.Good] (p : Leaf T A X) {f : A → B}

lemma norm_err (h : Fair f) (F : BS X) :
    |F.d 0 - √(volumeRate i.w B)| ≤ i.err p f F := by
  rw [← i.err_zero p h,abs_le]
  constructor
  · linarith [i.err_triangle p f 0 F]
  · linarith [i.err_dist p h F 0]

lemma move (h : Fair f) (F : BS X) (e : Equiv.Perm A) :
    F.d (F.mv (p.go p e.symm)) ≤
      fuzz i.w f (fun x => f (e x)) + 2 * i.err p f F := by
  apply (i.d_le_err p _ _ h (h.comp (.equiv e))).trans
  rw [err_mv,two_mul]
  simp

end Ink

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

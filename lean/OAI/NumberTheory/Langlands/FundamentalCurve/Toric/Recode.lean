module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Ink
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Spell
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove

/-!
# Recoding and scan extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

omit [Coherent R] in
lemma Dial.recode {G' : Type} [CommGroup G'] (d : Dial T G U W) (d' : Dial T G' V X)
    (p : Leaf T A Y) (t : A → G) (t' : A → G') (e : V ≃ U)
    (h : ∀ a v, e (d'.fly (t' a) v) = d.fly (t a) (e v)) :
    let k := (d.leaf.go d'.leaf e.symm).before Y
    k ≫ᵢ d'.lever p t' = d.lever p t ≫ᵢ k := by
  dsimp only [lever]
  spell (p ⊗ₚ d.leaf)
  rintro ⟨a,u⟩
  refine Prod.ext rfl ?_
  change d'.fly (t' a) (e.symm u) = e.symm (d.fly (t a) u)
  apply e.injective
  rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma Ink.zero_tensor_scan (i : Ink T) [i.Good]
    [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C] [Nonempty C]
    (p : Leaf T A X) (q : Leaf T B Y) (f : B → C) (l : Pen) :
    (0 : BS X) ⊗ₛ i.scan q f l =
      i.scan (p ⊗ₚ q) (fun u => f u.2) l := by
  rw [← BS.mv_braid,i.scan_tensor_zero _ p, ← Leaf.go_braid q p,i.mv_scan]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

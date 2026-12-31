module

public import OAI.NumberTheory.Langlands.LMS.Hom

/-!
# Revaluing a local metric system

Change the rank function, preserving the basic ranked properties but not necessarily
strict monotonicity. The result is represented by another local metric system via the
zero-distance quotient and completion.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS
open MeasureTheory
universe u

class RevalueAPI : Prop where
  exists_hom {C : Ac.{u}} [Tensor C] [Rows C] {t : Bool} (S : LMS C t)
      (v : ∀ {A}, S A → ℝ)
      (mono : ∀ {A} {x y : S A}, x ≤ y → v x ≤ v y)
      (modular : ∀ {A} (x y : S A), v (x ⊔ y) + v (x ⊓ y) = v x + v y)
      (zero : ∀ A, v (0 : S A) = 0)
      (shift : ∀ {A} (x : S A) r, v (shift x r) = v x + r)
      (act : ∀ {A B} (e : Row.Iso A B) (x : S A), v (S.act e x) = v x)
      (sum : ∀ {A B} (h : Row.Same A B) (x : S A) (y : S B),
        h.sum.dim * v (S.sum h x y) = A.dim * v x + B.dim * v y)
      (mul : ∀ {A B} (x : S A) (y : S B), v (S.mul x y) = v x + v y)
      (int : ∀ {A} (x y : S A),
        IntegrableOn (fun r => v y - v (y ⊓ BT.shift x r)) (Set.Ici 0)) :
      ∃ T : LMS C, ∃ f : S.Hom T, (∀ {A} (x : S A), rk (f x) = v x) ∧
        ∀ A, DenseRange (f.toFun : S A → T A)

end OAI.NumberTheory.Langlands.LMS

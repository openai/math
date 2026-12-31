module

public import OAI.NumberTheory.Langlands.ChipTensor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint
public import OAI.Algebra.Langlands.IntPushout

/-!
# Action by paint
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open Algebra.Langlands ArithmeticGeometry.Langlands

open EN MT Period
open scoped Ac TensorProduct

section
variable {p : ℕ} {E H : Type} [Field E] [NumberField E] [Group H] [TopologicalSpace H]
  {d : ℕ} (S : Sheet E H d) (n : ℕ)

public theorem ppow (ha : S.ell = p) : PPow p (Word S.K n) :=
  ⟨n, fun x => by rw [nsmul_eq_mul, Nat.cast_pow, ← ha, Word.pow_eq_zero, zero_mul]⟩

end
section

variable {p : ℕ} [Fact p.Prime]
variable [Env] {G : Geo finiteKit} [Control G] [Split G]
  {m : Mode} {s : ℝ}

variable (C : WChip G p m s)
variable {E H : Type} [Field E] [NumberField E] [Group H] [TopologicalSpace H]
  {d : ℕ} (S : Sheet E H d) (n : ℕ)

local notation "T" => Word S.K n
local notation "P" => S.O ⊗[ℤ] AinfC p

attribute [local instance] Algebra.TensorProduct.rightAlgebra IntPushout.flip

public def palette : Paint p S →+* Mor (G.socket.cell T) (G.socket.cell T) :=
  if ha : S.ell = p then
    have := ppow S n ha
    (C.tensor S.O P T).comp Paint.adic
  else (G.socket.cellRing S.O T).comp Paint.away

public section

theorem palette_away (ha : S.ell ≠ p) (x : Paint p S) :
    C.palette S n x = G.socket.cellRing S.O T (Paint.away x) := by
  rw [palette, dite_eq_right ha, RingHom.comp_apply]

theorem palette_adic (ha : S.ell = p) (x : Paint p S) :
    C.palette S n x =
      letI := ppow S n ha; C.tensor S.O P T (Paint.adic x) := by
  rw [palette, dite_eq_left ha, RingHom.comp_apply]

theorem palette_scalar (ha : S.ell = p) (x : AinfC p) :
    C.palette S n (Paint.scalar S x) =
      letI := ppow S n ha; C.act T x := by
  rw [C.palette_adic S n ha, Paint.adic_scalar]
  have := ppow S n ha
  exact C.tensor_left S.O P T x

theorem palette_ofO (x : S.O) :
    C.palette S n (Paint.ofO p S x) =
      G.socket.castMap (DistribSMul.toAddMonoidHom T x) := by
  by_cases ha : S.ell = p
  · have := ppow S n ha
    rw [C.palette_adic S n ha, Paint.adic_ofO]
    exact C.tensor_right S.O P T x
  · rw [C.palette_away S n ha, Paint.away_ofO, Socket.cellRing_apply]

theorem palette_natural (n' : ℕ) (a : T →ₗ[S.O] Word S.K n') (x : Paint p S) :
    C.palette S n' x ≫ₐ G.socket.castMap a =
      G.socket.castMap a ≫ₐ C.palette S n x := by
  by_cases ha : S.ell = p
  · have := ppow S n ha
    have := ppow S n' ha
    rw [C.palette_adic S n ha, C.palette_adic S n' ha]
    exact C.tensor_natural S.O P a _
  · rw [C.palette_away S n ha, C.palette_away S n' ha, Socket.cellRing_natural]

theorem stable_palette (ha : S.ell = p) [PPow p (Word S.K n)] {h f}
    (hf : Valid p s h f) (x : Paint p S) :
    ((G.socket.W.eval h).map (C.palette S n x)).push (C.val T h f) ≤ C.val T h f := by
  rw [C.palette_adic S n ha]
  exact C.stable_tensor S.O P T hf _

end
end

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip

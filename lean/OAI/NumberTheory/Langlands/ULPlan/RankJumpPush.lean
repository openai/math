module

public import OAI.NumberTheory.Langlands.ULPlan.TotalJump
import OAI.NumberTheory.Langlands.ULPlan.Eventually
public import OAI.NumberTheory.Langlands.ULPlan.TotalSub

/-!
# Transporting a subobject along rankedJump

Port of `TerminusInk` to lighter deps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac
open Filter

universe u v

private theorem push_jump' {A : Ac} [Abel A] {X Y : A}
    (e : X = Y) {S : Sb X} {T : Sb Y} (h : HEq S T) : (jump X Y).push S = T := by
  subst e
  rw [jump_self, Mor.aid_push, eq_of_heq h]

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [Serre.Available.{max u v}] [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable {X Y : ∀ i, C i}

theorem push_rankedJump (e : ∀ᶠ i in U.f, X i = Y i)
    (x : (U.ranked C).ok X)
    {S : ∀ i, Sb (X i)} {T : ∀ i, Sb (Y i)}
    (h : ∀ᶠ i in U.f, HEq (S i) (T i)) :
    (rankedJump e).hom.push ((U.ranked C).totalSub X S) = (U.ranked C).totalSub Y T := by
  have y := ranked_ok_congr e x
  refine ((U.ranked C).totalSub_push _ _ x y (fun _ => jump _ _) _).symm.trans ?_
  rw [totalSub_eq _ _ y, totalSub_eq _ _ y]
  congr 1
  exact (U.ranked C).sub_congr_ae _ ((e.and h).mono fun _ p => push_jump' p.1 p.2)

end OAI.NumberTheory.Langlands.ULPlan

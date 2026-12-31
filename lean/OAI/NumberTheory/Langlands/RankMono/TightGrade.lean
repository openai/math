module

public import OAI.NumberTheory.Langlands.RankedGrade
public import OAI.NumberTheory.Langlands.RankMono.RankMono

/-!
# Commutation of grading under tightness
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankMono

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]
variable (f : RankMono L M) {a b x : L}

theorem inf_of_sup (e : f a ⊔ f b = f (a ⊔ b)) : f (a ⊓ b) = f a ⊓ f b := by
  apply eq_of_le_of_rk_ge (le_inf (f.monotone inf_le_left) (f.monotone inf_le_right))
  apply le_of_eq
  apply add_left_cancel (a := rk (f a ⊔ f b))
  rw [Ranked.rk_sup_add_rk_inf, e, f.rk_apply, f.rk_apply, f.rk_apply, f.rk_apply,
    ← mul_add, ← mul_add, Ranked.rk_sup_add_rk_inf]

theorem grCut_of_sup (h : a ≤ b) (ha : f x ⊔ f a = f (x ⊔ a))
    (hb : f x ⊔ f b = f (x ⊔ b)) :
    grCut (f a) (f b) (f x) = f (grCut a b x) := by
  apply le_antisymm
  · rw [grCut, grCut, ← f.inf_of_sup hb]
    exact sup_le (f.monotone le_sup_left) (f.monotone le_sup_right)
  · rw [grCut_alt (f.monotone h), grCut_alt h, ha]
    exact le_inf (f.monotone inf_le_left) (f.monotone inf_le_right)

theorem sup_of_inf (e : f a ⊓ f b = f (a ⊓ b)) : f (a ⊔ b) = f a ⊔ f b := by
  symm
  apply eq_of_le_of_rk_ge (sup_le (f.monotone le_sup_left) (f.monotone le_sup_right))
  apply le_of_eq
  apply add_right_cancel (b := rk (f a ⊓ f b))
  rw [Ranked.rk_sup_add_rk_inf, e, f.rk_apply, f.rk_apply, f.rk_apply, f.rk_apply,
    ← mul_add, ← mul_add, Ranked.rk_sup_add_rk_inf]

end OAI.NumberTheory.Langlands.RankMono

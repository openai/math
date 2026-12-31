module

public import OAI.NumberTheory.Langlands.RankHom
public import OAI.NumberTheory.Langlands.RankMono.RankMono

/-!
# Rank homomorphisms and grading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]

namespace RankHom

variable (f : RankHom L M)

/-- Forget preservation of meet/join. -/
def toRankMono : RankMono L M where
  toFun := f
  monotone := f.monotone
  map_top := map_top _
  map_bot := map_bot _
  scale := f.scale
  scale_nonneg := f.scale_nonneg
  rk_apply := f.rk_apply

@[simp] theorem toRankMono_apply (x : L) : f.toRankMono x = f x := rfl

@[simp] theorem toRankMono_scale : f.toRankMono.scale = f.scale := rfl

theorem toRankMono_injective :
    Function.Injective (toRankMono (L := L) (M := M)) :=
  fun _ _ h => ext (fun x => congrArg (fun g : RankMono L M => g x) h) (congrArg RankMono.scale h)

end RankHom

namespace RankMono

variable (f : RankMono L M)

theorem map_sup_iff_map_inf (x y : L) :
    f (x ⊔ y) = f x ⊔ f y ↔ f (x ⊓ y) = f x ⊓ f y := by
  have he : rk (f (x ⊔ y)) + rk (f (x ⊓ y)) = rk (f x ⊔ f y) + rk (f x ⊓ f y) := by
    rw [rk_sup_add_rk_inf, rk_apply, rk_apply, rk_apply, rk_apply,
      ← mul_add, rk_sup_add_rk_inf, mul_add]
  constructor
  · intro h
    rw [h] at he
    exact eq_of_le_of_rk_ge (le_inf (f.monotone inf_le_left) (f.monotone inf_le_right))
      (add_left_cancel he).ge
  · intro h
    rw [h] at he
    symm
    exact eq_of_le_of_rk_ge (sup_le (f.monotone le_sup_left) (f.monotone le_sup_right))
      (add_right_cancel he).le

variable (h : ∀ x y, f (x ⊔ y) = f x ⊔ f y)

include h in
/-- Upgrade a binary sup-preserving grading to a lattice homomorphism. -/
def toRankHom : RankHom L M where
  toFun := f
  map_sup' := h
  map_inf' x y := (f.map_sup_iff_map_inf x y).mp (h x y)
  map_top' := f.map_top
  map_bot' := f.map_bot
  scale := f.scale
  scale_nonneg := f.scale_nonneg
  rk_apply' := f.rk_apply

@[simp] theorem toRankHom_apply (x : L) : f.toRankHom h x = f x := rfl

@[simp] theorem toRankHom_scale : (f.toRankHom h).scale = f.scale := rfl

@[simp] theorem toRankMono_toRankHom : (f.toRankHom h).toRankMono = f := rfl

end RankMono

end OAI.NumberTheory.Langlands

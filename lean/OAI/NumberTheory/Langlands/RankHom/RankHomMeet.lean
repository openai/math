module

public import OAI.NumberTheory.Langlands.RankHom

/-!
# Rank morphisms via meets only
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankHom

/-- A meet hom scaling ranks (also the boundary ranks) is a bounded lattice hom. -/
def ofMeet {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
    [Lattice M] [BoundedOrder M] [Ranked M]
    (f : L → M) (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (c : ℝ) (hc : 0 ≤ c) (hr : ∀ x, rk (f x) = c * rk x)
    (ht : rk (⊤ : M) = c * rk (⊤ : L)) (hb : rk (⊥ : M) = c * rk (⊥ : L)) :
    RankHom L M where
  toFun := f
  map_inf' := hinf
  scale := c
  scale_nonneg := hc
  rk_apply' := hr
  map_top' := eq_of_le_of_rk_ge le_top (by rw [hr, ht])
  map_bot' := Eq.symm (eq_of_le_of_rk_ge bot_le (by rw [hr, hb]))
  map_sup' x y := by
    have hm : Monotone f := fun a b h =>
      inf_eq_left.mp (by rw [← hinf, inf_eq_left.mpr h])
    refine Eq.symm (eq_of_le_of_rk_ge
      (sup_le (hm le_sup_left) (hm le_sup_right)) (le_of_eq ?_))
    rw [← add_left_inj (rk (f x ⊓ f y)), rk_sup_add_rk_inf, ← hinf]
    simp only [hr, ← mul_add, rk_sup_add_rk_inf]

end OAI.NumberTheory.Langlands.RankHom

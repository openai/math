module

public import OAI.NumberTheory.Langlands.Meter.Split
public import OAI.NumberTheory.Langlands.RankMono.RankMono

/-!
# Binary splittings of images
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open Meter

variable {L M : Type*} [Lattice L] [Lattice M] [Ranked M] [BoundedOrder M]
variable {x a b : L} {c d : M}

structure Cleaves (f : L → M) (x a b : L) (c d : M) : Prop where
  split : Binary c d (f x)
  left : f x ⊓ c = f (x ⊓ a)
  right : f x ⊓ d = f (x ⊓ b)

namespace Cleaves

variable {f : L → M}

omit [Ranked M] [BoundedOrder M] in
lemma eq (h : Cleaves f x a b c d) : f (x ⊓ a) ⊔ f (x ⊓ b) = f x := by
  rw [← h.left, ← h.right]
  exact h.split

lemma of_sup (dis : Disjoint c d)
    (l : f (x ⊓ a) ≤ c) (r : f (x ⊓ b) ≤ d) (e : f (x ⊓ a) ⊔ f (x ⊓ b) = f x) :
    Cleaves f x a b c d where
  split := e ▸ (Binary.of_le_left l).sup (.of_le_right r)
  left := by
    conv_lhs => rw [← e]
    exact Binary.sup_inf_cancel dis l r
  right := by
    conv_lhs => rw [← e, sup_comm]
    exact Binary.sup_inf_cancel dis.symm r l

lemma map (h : Binary a b x) (dis : Disjoint c d)
    (mo : Monotone f) (sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (l : f a ≤ c) (r : f b ≤ d) : Cleaves f x a b c d :=
  of_sup dis ((mo inf_le_right).trans l) ((mo inf_le_right).trans r)
    (by rw [← sup, h])

lemma rank [Ranked L] [BoundedOrder L] (h : Binary a b x) (g : RankMono L M)
    (dis : Disjoint (g a) (g b)) : Cleaves g x a b (g a) (g b) := by
  have l := g.monotone (inf_le_right (a := x) (b := a))
  have r := g.monotone (inf_le_right (a := x) (b := b))
  refine of_sup dis l r (eq_of_le_of_rk_ge
    (sup_le (g.monotone inf_le_left) (g.monotone inf_le_left)) ?_)
  have t := rk_sup_add_rk_inf (g (x ⊓ a)) (g (x ⊓ b))
  rw [(dis.mono l r).eq_bot, ← g.map_bot, g.rk_apply, g.rk_apply, g.rk_apply,
    ← mul_add, ← rk_sup_add_rk_inf, h, mul_add, ← g.rk_apply x] at t
  exact le_of_add_le_add_right ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (rk_mono bot_le) g.scale_nonneg)).trans t.ge)

end Cleaves

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

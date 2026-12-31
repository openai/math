module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Deck
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.WeaveRank

/-!
# Port action on arithmetic readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections OrderDual

namespace Seat

variable {R : Arith} {K : Sky} {S : Static} (k : Seat R K) (b : MountOp S R)
  {A B C : Alphabet}

/-- Port action on a reading, one width. -/
def laceAt (p : Port A B) (w : ℝ) (x : k.Ecut (b.r.tile A) w) :
    k.Ecut (b.r.tile B) w :=
  toDual (b.r.weave (k.t.T w) p x.ofDual)

theorem lace_apply (p : Port A B) (x : k.Ink (b.r.tile A)) (w : ℝ) :
    k.lace b p x w = k.laceAt b p w (x w) := rfl

section
variable (p : Port A B) (w : ℝ) (x y : k.Ecut (b.r.tile A) w)

theorem laceAt_top : k.laceAt b p w ⊤ = ⊤ := b.r.weave_bot _ _

theorem laceAt_bot : k.laceAt b p w ⊥ = ⊥ := b.r.weave_top _ _

theorem laceAt_sup :
    k.laceAt b p w (x ⊔ y) = k.laceAt b p w x ⊔ k.laceAt b p w y :=
  b.r.weave_inf _ _ _ _

theorem laceAt_inf :
    k.laceAt b p w (x ⊓ y) = k.laceAt b p w x ⊓ k.laceAt b p w y :=
  b.r.weave_sup _ _ _ _

private theorem rk_dual {R : Arith} {X : R.G} (x : (Sb X)ᵒᵈ) :
    rk x = rk (⊤ : Sb X) - rk x.ofDual :=
  (rk_toDual x.ofDual).trans (by rw [Ranked.dualOffset_eq, Sb.rk_bot, zero_add])

theorem rk_laceAt : rk (k.laceAt b p w x) = rk x := by
  rw [rk_dual, rk_dual x]
  dsimp only [laceAt]
  rw [ofDual_toDual, ← b.r.weave_top (k.t.T w) p, b.r.rk_weave, b.r.rk_weave]

private theorem laceAt_tensor (x : (k.t.T w).Cut) (y : (b.r.tile A).Cut) :
    k.laceAt b p w (toDual (x.tensor y)) = toDual (x.tensor (b.r.pass p y)) :=
  b.r.weave_tensor _ _ _ _

theorem laceAt_slot (f : Profile K.G) :
    k.laceAt b p w (k.slot (b.r.tile A) w f) = k.slot (b.r.tile B) w f := by
  unfold slot
  rw [← Sb.tensor_top, laceAt_tensor, b.r.pass_top, Sb.tensor_top]

theorem laceAt_st (x : (b.r.tile A).Cutᵒᵈ) :
    k.laceAt b p w (k.st (b.r.tile A) w x) =
      k.st (b.r.tile B) w (toDual (b.r.pass p x.ofDual)) := by
  unfold st
  rw [← Sb.top_tensor, laceAt_tensor, Sb.top_tensor]
  rfl

end

theorem lace_refl (x : k.Ink (b.r.tile A)) : k.lace b (.refl A) x = x := by
  funext w
  exact b.r.weave_refl _ _

theorem lace_trans (p : Port A B) (q : Port B C) (x : k.Ink (b.r.tile A)) :
    k.lace b (p.trans q) x = k.lace b q (k.lace b p x) := by
  funext w
  exact b.r.weave_trans _ _ _ _

theorem laceAt_indep {p : Port A C} {q : Port B C} (hpq : p.Apart q)
    (w : ℝ) (x : k.Ecut (b.r.tile A) w) (y : (b.r.tile B).Cutᵒᵈ) :
    rk (k.laceAt b p w x ⊓ k.laceAt b q w (k.st (b.r.tile B) w y)) = rk x * rk y := by
  rw [laceAt_st, rk_dual, rk_dual x, rk_dual y, b.r.rk_tile_top B]
  simp only [ofDual_inf, laceAt, st, ofDual_toDual, ← Sb.top_tensor]
  have aux := b.r.rk_weave_indep (k.t.T w) hpq ⊤ y.ofDual
  rw [b.r.weave_top, top_inf_eq] at aux
  have aux2 (u v : ((k.t.T w).tensor (b.r.tile C)).Cut) :
      rk (u ⊔ v) = rk u + rk v - rk (u ⊓ v) := eq_sub_of_add_eq (rk_sup_add_rk_inf ..)
  rw [← b.r.weave_top (k.t.T w) p, b.r.rk_weave,
    aux2, b.r.rk_weave, aux, b.r.rk_weave_indep (k.t.T w) hpq]
  ring

theorem rk_trait_dual {b : MountOp S R} (hb : b.Valid) (d : S.Cut A) :
    rk (toDual (b.trait d)) = rk d := by
  rw [rk_dual, ofDual_toDual, hb.rk_trait, b.r.rk_tile_top A, sub_sub_cancel]

end Seat
end OAI.NumberTheory.Langlands.GaloisReciprocity

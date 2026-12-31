module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Sonde
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Excess

/-!
# Slot excess
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


def Skim {N : Ac.{0}} [Tensor N] (T : Tray) (F : Face) (r : RateCard) (c : Cost N)
    (w : Weave N Badge) (R ε : ℝ) :=
  ∀ ⦃s t X A⦄, Balloon T F s t R X → Stow T s t X A →
    excess w c (T.cell (X ∪ A)) ≤ ε * r.rate t.pay

namespace Road

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
variable {P : Settings} {T : Tray} {F : Face}

variable (d : Road U N P T F)
    {X A : Tokens} {t : Token} {s : ℕ} [Couple] [ColKit]

lemma skim_fixed (p : Budget) (l : (3*T.card + 1)*P.δ ≤ p.e/3)
    (b : Balloon T F s t P.R X) (a : Stow T s t X A) :
    ∀ᶠ i in U.f, excess (d.w i) (d.c i) (T.cell (X ∪ A)) ≤ p.e * (d.r i).rate t.pay := by
  have e : (steps T s A : ℝ)*P.δ < (T.card+1 : ℝ)*P.δ :=
    mul_lt_mul_of_pos_right
      (lt_add_of_le_of_pos (Nat.cast_le.mpr (steps_le _ d.names a.valid)) one_pos) P.δpos
  filter_upwards [d.stock,(d.accumulation b a).eventually e,d.blank_close b a] with i h k v
  have w : d.loose X i = d.weight X i :=
    h.plain_null (d.names.fits b.valid) (b.plain.dust T)
  change d.loose (X ∪ A) i - d.loose X i ≤ _ * (d.r i).rate t.pay at k
  rw [w] at k
  change d.loose (X ∪ A) i - d.weight (X ∪ A) i ≤ _

  have z : (T.card + 1)*P.δ + (3*T.card+1)*P.δ ≤ p.e := by
    linarith [mul_nonneg (Nat.cast_nonneg T.card) P.δpos.le,p.positive]
  linarith only [k,(abs_le.mp v).1,
    mul_le_mul_of_nonneg_right z ((d.r i).pos t.pay).le]

lemma skim (p : Budget) (l : (3*T.card + 1)*P.δ ≤ p.e/3) :
    ∀ᶠ i in U.f, Skim T F (d.r i) (d.c i) (d.w i) P.R p.e := by
  have z : ∀ᶠ i in U.f, ∀ s ∈ F.slots, ∀ t ∈ T.kit.tokens,
      ∀ X ∈ T.kit.tokens.powerset, Balloon T F s t P.R X →
      ∀ A ∈ T.kit.tokens.powerset, Stow T s t X A →
      excess (d.w i) (d.c i) (T.cell (X ∪ A)) ≤ p.e * (d.r i).rate t.pay := by
    simp only [eventually_all_finset,eventually_imp_distrib_left]
    intros s _ t _ X _ a A _ b
    exact d.skim_fixed p l a b
  filter_upwards [z] with i g s t X A a b
  obtain ⟨y,m,e⟩ := mem_image.mp a.hit.mem
  exact g _ a.active _ (Token.pay_injective e ▸ a.valid m) _ (mem_powerset.mpr a.valid) a
    _ (mem_powerset.mpr b.valid) b

end Road


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

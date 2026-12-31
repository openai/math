module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.BoardWire

/-!
# Inverting a book onto the board
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B}
  {c : Backdrop T} {S : Static} {b : MountOp S B.R} {i : Alphabet}

theorem raw_le (x y : Spot c b i) : raw x ≤ raw y ↔ y ≤ x := Iff.rfl

theorem raw_inf (x y : Spot c b i) : raw (x ⊓ y) = raw x ⊔ raw y := rfl

theorem raw_sup (x y : Spot c b i) : raw (x ⊔ y) = raw x ⊓ raw y := rfl

theorem raw_bot : raw (⊥ : Spot c b i) = ⊤ := rfl

theorem raw_top : raw (⊤ : Spot c b i) = ⊥ := rfl

theorem continuous_raw : Continuous (raw (c := c) (b := b) (i := i)) :=
  Isometry.continuous (Isometry.of_dist_eq fun _ _ => rfl)

variable (c b)
  (D : Degree ((duo T).pred (b.spark i)))

def coin : Degree (Spot c b i) where
  toFun x := D (raw x) + ↑(-D.total)
  bot := by rw [raw_bot, ← D.coe_total, ← EReal.coe_add]; simp
  top_ne_bot := by rw [raw_top,D.bot,zero_add]; exact EReal.coe_ne_bot _
  bounded := by
    obtain ⟨C,h⟩ := D.bounded
    refine ⟨C+ -D.total, fun x => ?_⟩
    rw [EReal.coe_add]
    exact add_le_add (h _) le_rfl
  supermod := by
    intro x y
    beta_reduce
    rw [raw_sup, raw_inf, add_add_add_comm,
      add_add_add_comm (D (raw x ⊓ raw y)), add_comm (D (raw x ⊓ raw y))]
    exact add_le_add (D.supermod ..) le_rfl
  usc := by
    rw [← metric_eq_ranked]
    exact (D.upperSemicontinuous.comp continuous_raw).add' upperSemicontinuous_const
      (fun _ => EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))

theorem coin_apply (x : Spot c b i) :
    coin c b D x = D (raw x) + ↑(-D.total) := rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

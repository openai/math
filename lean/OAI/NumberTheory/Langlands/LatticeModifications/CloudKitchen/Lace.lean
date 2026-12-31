module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Bias

/-!
# Ribbon for literal grain recipes at receipts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open ArithmeticIntersections Arith ArithmeticShtukas.Vitrine

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun]
variable (W : Warehouse S)

abbrev lace (b : Bias W.B.R) : Ribbon W.bg.N.op :=
  fun d => b.atRank (d : ℝ)⁻¹

lemma lace_correct [W.Equipped] (b : Bias W.B.R) :
    Correct W.foundry.costumer (lace W b) := by
  intro d
  change (d : ℝ) * W.foundry.rank (b.atRank (d : ℝ)⁻¹) = 1
  have p : (0 : ℝ) < d := by exact_mod_cast d.pos
  rw [W.rank_eq]
  dsimp only
  rw [b.calibrated (inv_pos.mpr p),mul_inv_cancel₀ p.ne']

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

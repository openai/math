module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Gross
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

/-!
# Barrier price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {I K : Type} [Fintype I] [Fintype K]
    {X : Block W f I} {Y : Block W f K}
    {R : ℝ} {d : I → M → ℝ} {g : K → M → ℝ}

def price (X : Block W f I) (d : I → M → ℝ) (R : ℝ) (x) :=
  X.barrier (R^8) x + X.fees d R x

lemma price_tensor (X : Block W f I) (Y : Block W f K) (d : I → M → ℝ)
    (g : K → M → ℝ) (R : ℝ) (x) :
    (X.tensor Y).price (Sum.elim d g) R x =
      (X.right Y.toStage).price d R x + (Y.pad X.toStage).fees g R x := by
  rw [price, price, fees_tensor, ← add_assoc]
  rfl

namespace Fair

open CategoryTheory.Langlands

variable [TensorExact C]

omit [Fintype I] in
lemma barrier (h : X.Fair d R) :
    Sound X.present (fun _ => 0) (R^8) :=
  X.barrier_sound h.exact (pow_nonneg h.nonneg _)

lemma priceReg (h : X.Fair d R) :
    Regular (X.price d R) (R^8 + Fintype.card I * R) :=
  h.barrier.regular.add h.regular

omit [Fintype I] in
lemma barrier_top (h : X.Fair d R) : X.barrier (R^8) ⊤ = 0 :=
  h.barrier.toll_top

lemma price_top (h : X.Fair d R) :
    X.price d R ⊤ = X.fees d R ⊤ := by rw [price, h.barrier_top, zero_add]


lemma price_le (h : X.Fair d R) (x) : X.price d R x ≤ X.fees d R x := by
  rw [price]
  exact add_le_of_nonpos_left (h.barrier.nonpos x)

lemma gross_le (h : X.Fair d R) {G} (hg : Score.L1 G) :
    gross (X.price d R) G ≤ gross (X.fees d R) G :=
  div_le_div_of_nonneg_right ((h.priceReg.ticket hg).le (h.regular.ticket hg)
    h.price_top fun _ => h.price_le _) (rk_nonneg _)

lemma price_wire {σ} (h : X.Fair d R) (e : X.Wire Y σ) (hd : ∀ i, d i = g (σ i))
    (x : Sb X.out) :
    Y.price g R (e.out.sub x) = X.price d R x :=
  congrArg₂ _ (Stage.barrier_link h.exact h.barrier.nonneg e.toLink x) (h.fees_wire e hd x)

lemma price_pad [TensorMeasured D] (h : X.Fair d R) (Z : Stage f) :
    Pads (Y := Z.out) (X.price d R) ((X.pad Z).price d R) :=
  (Stage.barrier_pad h.exact h.barrier.nonneg X.toStage Z).add (h.fees_pad Z)

lemma price_splits {S : K → Block W f I} (hS : (Block.sum S).Fair d R)
    (h : ∀ k, (S k).Fair d R) :
    Splits (X := fun k => (S k).out) ((Block.sum S).price d R)
      (fun k => (S k).price d R) :=
  (Stage.barrier_splits hS.exact hS.barrier.nonneg (fun k => (S k).toStage)).add
    (hS.fees_splits h)

end Fair

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

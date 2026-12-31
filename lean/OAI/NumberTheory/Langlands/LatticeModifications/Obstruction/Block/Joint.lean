module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Cell

/-!
# Joint earnings and support
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

open CategoryTheory.Langlands

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {I K : Type} [Fintype I] [Fintype K]
    {X : Block W f I} {Y : Block W f K}
    {R : ℝ} {d : I → M → ℝ} {g : K → M → ℝ}
variable {μ ν U V : ℝ}

lemma Steady.tensor_mean (h : X.Steady d R μ V) (k : Y.Steady g R ν U) :
    (X.tensor Y).fees (Sum.elim d g) R ⊤ =
      (μ+ν) * rk (⊤ : Sb (X.out ⊗ₒ Y.out)) := by
  rw [fees_tensor,(h.right _).calm.mean,(k.padded _).mean, add_mul]

lemma Fair.tensor_center (h : X.Fair d R) (k : Y.Fair g R)
    {F : Score (Sb (X.out ⊗ₒ Y.out))} (hf : F.L1) (μ ν : ℝ) :
    gross (center ((X.tensor Y).fees (Sum.elim d g) R) (μ+ν)) F =
      gross (center ((X.right Y.toStage).fees d R) μ) F +
      gross (center ((Y.pad X.toStage).fees g R) ν) F := by
  rw [← ((h.right Y.toStage).regular.center μ).gross_add
    ((k.pad X.toStage).regular.center ν) hf]
  have e : ∀ x : Sb (X.out ⊗ₒ Y.out),
      center ((X.tensor Y).fees (Sum.elim d g) R) (μ+ν) x =
        center ((X.right Y.toStage).fees d R) μ x +
        center ((Y.pad X.toStage).fees g R) ν x := by
    intro x; unfold center; rw [fees_tensor]; ring
  rw [funext e]
  rfl

variable [TensorExact C] [TensorMeasured D]


omit [TensorMeasured D] in
lemma Fair.tensor_earn (h : X.Fair d R) (k : Y.Fair g R)
    {F : Score (Sb (X.out ⊗ₒ Y.out))} (hf : F.L1) (G) :
    earn ((X.tensor Y).price (Sum.elim d g) R) G F =
      earn ((X.right Y.toStage).price d R) G F +
      gross ((Y.pad X.toStage).fees g R) F := by
  rw [earn,funext (price_tensor X Y d g R), earn, ← add_sub_right_comm]
  exact congrArg (· - _) ((h.right Y.toStage).priceReg.gross_add
    (k.pad X.toStage).regular hf)

lemma Steady.supported (h : X.Steady d R μ V) (Z : Stage f)
    {F : Score (Sb Z.out)} (hf : F.L1)
    {T} (ht : 1 ≤ T) (support : ∀ t, Z.barrier T (F.ge t) = 0) :
    let F' := (post X.out Z.out).mapScore F
    μ * F'.nmean ≤ gross ((X.pad Z).fees d R) F' := by
  dsimp only
  rw [← gross_flat μ (hf.mapScore (post X.out Z.out))]
  apply div_le_div_of_nonneg_right _ (rk_nonneg _)
  have hf' := hf.mapScore (post X.out Z.out)
  refine ((Regular.flat μ).ticket hf').le
    ((h.toFair.pad Z).regular.ticket hf') (h.padded Z).mean.symm ?_
  intro t
  rw [RankHom.ge_mapScore,RankHom.rk_apply]
  have l := h.toFair.fees_lower Z ht _ (support t)
  rw [h.calm.mean,Sb.rk_top,mul_comm (rk _), mul_assoc] at l
  exact l


lemma tensor_floor (h : X.Fair d R) (k : Y.Steady g R ν V)
    (hy : 0 < len D Y.out)
    {F : Score (Sb X.out)} (hf : F.L1)
    {T} (ht : 1 ≤ T) (support : ∀ t, X.barrier T (F.ge t) = 0)
    (G : Score (Sb X.out)) :
    let p := post Y.out X.out
    earn (X.price d R) G F + ν * (p.mapScore F).nmean ≤
      earn ((X.tensor Y).price (Sum.elim d g) R) (p.mapScore G) (p.mapScore F) := by
  intro p
  rw [h.tensor_earn k.toFair (hf.mapScore p)]
  exact add_le_add ((h.raw_post Y.toStage).earn_le hy hf G)
    (k.supported X.toStage hf ht support)

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

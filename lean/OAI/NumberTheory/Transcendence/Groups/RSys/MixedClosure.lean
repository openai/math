module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Mixed
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-!
# Weight properties and tensor constructions

In particular, `GoodWeights` is tensor-closed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*} {h : HT → I}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}
variable {t : RSys K I Unit}


variable (K h) in
lemma unit_goodWeights : (unit K I).GoodWeights h :=
  (unit_pureWeight K h).goodWeights (unit_isMHS K h)

lemma Weights.sum (hx : X.Weights h) (hy : Y.Weights h) : (X.sum Y).Weights h where
  exhausts := hx.exhausts.sum hy.exhausts
  isSub_W w := by
    rw [sum_W]
    exact (hx.isSub_W w).sum (hy.isSub_W w)

lemma Weights.tens (hx : X.Weights h) (hy : Y.Weights h) : (X.tens Y).Weights h where
  exhausts := hx.exhausts.tens hy.exhausts
  isSub_W w := by
    rw [hx.exhausts.tens_W hy.exhausts]
    exact IsSub.convSub_tens hx.isSub_W hy.isSub_W w

lemma Weights.dual (hx : X.Weights h) : X.dual.Weights h where
  exhausts := hx.exhausts.dual
  isSub_W w := by
    rw [hx.exhausts.dual_W]
    exact (hx.isSub_W _).dual

lemma GoodWeights.sum (hx : X.GoodWeights h) (hy : Y.GoodWeights h) :
    (X.sum Y).GoodWeights h :=
  (hx.weights.sum hy.weights).goodWeights (hx.mhs.sum hy.mhs)

lemma GoodWeights.tens (hx : X.GoodWeights h) (hy : Y.GoodWeights h) :
    (X.tens Y).GoodWeights h :=
  (hx.weights.tens hy.weights).goodWeights (hx.mhs.tens hy.mhs)

lemma GoodWeights.dual (hx : X.GoodWeights h) : X.dual.GoodWeights h :=
  hx.weights.dual.goodWeights hx.mhs.dual


variable (K h) in
lemma tensorClosed_weights :
    Pred.TensorClosed (K := K) (fun _ _ _ X => X.Weights h) where
  unit := (unit_goodWeights K h).weights
  sum _ _ _ _ _ _ _ _ := Weights.sum
  tens _ _ _ _ _ _ _ _ := Weights.tens
  dual _ _ _ _ := Weights.dual
  subquotient _ _ _ _ _ _ _ _ := Weights.subquotient

lemma Weights.generatedBy (hy : Y.Weights h) (hs : X.GeneratedBy Y) : X.Weights h :=
  (tensorClosed_weights K h).generatedBy hy hs

lemma Weights.eval (hx : X.Weights h) (e : TensorExpr) : (X.eval e).Weights h :=
  (tensorClosed_weights K h).eval hx e

variable (K h) in
lemma tensorClosed_goodWeights :
    Pred.TensorClosed (K := K) (fun _ _ _ X => X.GoodWeights h) where
  unit := unit_goodWeights K h
  sum _ _ _ _ _ _ _ _ := GoodWeights.sum
  tens _ _ _ _ _ _ _ _ := GoodWeights.tens
  dual _ _ _ _ := GoodWeights.dual
  subquotient _ _ _ _ _ _ _ _ := GoodWeights.subquotient

lemma GoodWeights.generatedBy (hy : Y.GoodWeights h) (hs : X.GeneratedBy Y) : X.GoodWeights h :=
  (tensorClosed_goodWeights K h).generatedBy hy hs

lemma GoodWeights.eval (hx : X.GoodWeights h) (e : TensorExpr) : (X.eval e).GoodWeights h :=
  (tensorClosed_goodWeights K h).eval hx e

namespace TateAction

variable (ht : t.TateAction h)
include ht

lemma linePow_hasMHS (a : ℤ) : (t.linePow a).HasMHS h (MHS.step Unit (-a)) := by
  apply HasMHS.step
  intro z
  ext ⟨⟩ ⟨⟩
  rw [← gl1_val, linePow_T, map_zpow, ht, Matrix.smul_apply, one_apply_eq,
    smul_eq_mul, mul_one, hodgeChar_apply, ← mul_zpow, _root_.inv_zpow]
  simp

lemma hasMHS : t.HasMHS h (MHS.step Unit (-1)) := by
  simpa using ht.linePow_hasMHS 1

lemma isMHS : t.IsMHS h := ht.hasMHS.isMHS

lemma goodWeights : t.GoodWeights h := ht.pureWeight.goodWeights ht.isMHS


variable (X)

lemma tateTwist_hodgePiece (a : ℤ) (i) :
    (X.tateTwist t a).hodgePiece h i = X.hodgePiece h (i + (a,a)) := by
  ext v
  rw [mem_hodgePiece, mem_hodgePiece]
  refine forall_congr' fun z => ?_
  rw [tateTwist_T, ht, gl_smul_val, smul_mulVec, _root_.inv_zpow,
    Units.val_inv_eq_inv_val, inv_smul_eq_iff₀ (Units.ne_zero _), smul_smul,
    hodgeChar_add, mul_comm, Units.val_zpow_eq_zpow_val, Units.val_mul, mul_zpow]
  rfl

lemma tateTwist_F (a p : ℤ) :
    (X.tateTwist t a).F h p = X.F h (p+a) := by
  symm
  unfold F
  rw [← Equiv.iSup_comp (Equiv.addRight (a,a))]
  simp only [Equiv.coe_addRight, Prod.fst_add, add_le_add_iff_right, ht.tateTwist_hodgePiece]


lemma tateTwist_FdR (a p : ℤ) :
    (X.tateTwist t a).FdR h p = X.FdR h (p+a) := by
  rw [FdR, FdR, ht.tateTwist_F, tateTwist, lineTwist_dRSub]

lemma tateTwist_W (a w : ℤ) :
    (X.tateTwist t a).W h w = X.W h (w+2*a) := by
  symm
  unfold W
  rw [← Equiv.iSup_comp (Equiv.addRight (a,a))]
  refine iSup_congr fun i => ?_
  simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, ht.tateTwist_hodgePiece]
  rw [add_add_add_comm, two_mul, add_le_add_iff_right]

end TateAction

lemma Weights.tateTwist (hx : X.Weights h) (ht : t.TateAction h) (a : ℤ) :
    (X.tateTwist t a).Weights h :=
  (tensorClosed_weights K h).tateTwist hx ht.goodWeights.weights a

lemma GoodWeights.tateTwist (hx : X.GoodWeights h) (ht : t.TateAction h) (a : ℤ) :
    (X.tateTwist t a).GoodWeights h :=
  (tensorClosed_goodWeights K h).tateTwist hx ht.goodWeights a

lemma IsMHS.tateTwist (hx : X.IsMHS h) (ht : t.TateAction h) (a : ℤ) :
    (X.tateTwist t a).IsMHS h :=
  (tensorClosed_isMHS K h).tateTwist hx ht.isMHS a


variable {p p' : ℤ → Pred K I}

lemma Mixed.dual (hx : X.Mixed h p)
    (hp : ∀ w (a : FI) [Nonempty a] (Y : RSys K I a), p w Y → p' (-w) Y.dual) :
    X.dual.Mixed h p' where
  toGoodWeights := hx.toGoodWeights.dual
  prop hs hw := by simpa using hp _ (.of _) _ (hx.prop hs.dual hw.dual)

lemma Mixed.tateTwist (hx : X.Mixed h p) (ht : t.TateAction h) (i : ℤ)
    (hp : ∀ w (a : FI) [Nonempty a] (Y : RSys K I a), p w Y → p' (w - 2*i) (Y.tateTwist t i)) :
    (X.tateTwist t i).Mixed h p' where
  toGoodWeights := hx.toGoodWeights.tateTwist ht i
  prop hs hw := by
    have s := hs.tateTwist t (-i)
    simp at s
    simpa using hp _ (.of _) _ (hx.prop s (hw.tateTwist ht (-i)))

end OAI.NumberTheory.Transcendence.Groups.RSys

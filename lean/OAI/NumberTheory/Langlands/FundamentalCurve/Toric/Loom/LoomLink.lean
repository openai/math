module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Loom.LoomWord
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Echo
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Spell

/-!
# Recoding link algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link
open scoped Ac Reg
variable {R : Arith} [NeutralTensor R] {T : Press R} {X Z W : Reg R}

namespace Loom
variable (p : Loom)
variable (a : Leaf T p.Word X) (z : Leaf T p.Pair Z)

def zip (v : p.Vec) : Link.On X Z :=
  (a ⊗ₚ z).go (a ⊗ₚ z) (p.ride v).symm

lemma zip_zero : p.zip a z 0 = Link.refl _ := by
  unfold zip
  spell (a ⊗ₚ z)
  intro x
  change (p.ride 0).symm x = x
  rw [← ride_neg,neg_zero,ride_zero]

lemma zip_add (v w : p.Vec) :
    p.zip a z (v+w) = p.zip a z v ≫ᵢ p.zip a z w := by
  unfold zip
  spell (a ⊗ₚ z)
  intro x
  change (p.ride (v+w)).symm x = (p.ride w).symm ((p.ride v).symm x)
  rw [← ride_neg, ← ride_neg, ← ride_neg, ← ride_add, neg_add_rev]

lemma zip_neg (v : p.Vec) : p.zip a z (-v) = (p.zip a z v).symm := by
  unfold zip
  spell (a ⊗ₚ z)
  intro x
  change (p.ride (-v)).symm x = p.ride v x
  rw [← ride_neg, neg_neg]


lemma zip_sub (v w : p.Vec) :
    p.zip a z (v-w) = p.zip a z v ≫ᵢ (p.zip a z w).symm := by
  rw [sub_eq_add_neg,zip_add,zip_neg]

lemma zip_reps (v : p.Vec) (n : ℕ) :
    p.zip a z (n • v) = (p.zip a z v).reps n := by
  induction n with
  | zero => rw [zero_smul,zip_zero,reps]
  | succ n ih => rw [succ_nsmul,zip_add,ih,reps]

def flip : Link Z Z := z.go z (.prodComm _ _)

lemma zip_flip (v : p.Vec) :
    p.zip a z v ≫ᵢ (p.flip z).before X =
      (p.flip z).before X ≫ᵢ (p.zip a z v).symm := by
  unfold zip flip
  spell (a ⊗ₚ z)
  rintro ⟨x,y⟩
  change ((x.1 - p.disp v y, x.2), y.swap) =
      ((x.1 + p.disp v y.swap, x.2), y.swap)
  rw [disp_swap,sub_eq_add_neg]

private lemma zip_two (v w : p.Vec) :
    p.zip a z v ≫ᵢ (p.flip z).before X ≫ᵢ p.zip a z (v+w) =
      (p.flip z).before X ≫ᵢ p.zip a z w := by
  rw [← assoc_seq, zip_flip, assoc_seq, zip_add, ← assoc_seq (symm _),
    symm_seq,refl_seq]

lemma swap (v w : p.Vec) : (p.zip a z v).Swap (p.zip a z w) :=
  ⟨_,_, p.zip_two a z v w, by rw [add_comm v w, zip_two]⟩

end Loom
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

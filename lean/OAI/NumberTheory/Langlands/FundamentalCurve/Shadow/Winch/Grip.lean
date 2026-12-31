module

public import OAI.NumberTheory.Langlands.Transverse.Projects.Measured
public import OAI.NumberTheory.Langlands.TensorOp
import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.OpLength
import OAI.NumberTheory.Langlands.OpExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Project onto and project into

Uniform rank-maximizing projections in either direction, for arbitrary
arrows between a wire and another object, tested by any measured realization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch

open CategoryTheory.Langlands
open Transverse
open scoped Ac

variable {C S K : Ac.{0}} [Tensor C] [Tensor S] [Tensor K]
variable [Abel K] [Measured K] [TensorMeasured K]
variable {r : C → ℝ}


section

variable (j : TFun C S) (F : TFun S K) (hm : ∀ X, len K (F (j X)) = r X)
variable {X Y W : C} {A : S}

def run (p : Mor (X ⊗ₒ W) (Y ⊗ₒ W)) : Mor (j X ⊗ₒ j W) (j Y ⊗ₒ j W) :=
  (j.mul X W).hom ≫ₐ j.map p ≫ₐ (j.mul Y W).inv

include hm

theorem rank_after {p : Mor (X ⊗ₒ W) (Y ⊗ₒ W)} (hw : r W = 1)
    (hp : Projects r p (r Y) 0) (f : Mor A (j X)) :
    (len K).rk (F.map ((f ▷ₐ j W) ≫ₐ run j p)) = min ((len K).rk (F.map f)) (r Y) := by
  have h := hp.measuredImage (j.seq F) hm (F.map f).range
  rw [hw, mul_one] at h
  rw [(tRight_exact _).sub_range, ← Mor.range_seq, ← Mor.range_seq, Mor.seq_assoc] at h
  unfold run
  have k : (F.map (j.mul Y W).inv).Monic := (F.iso _).inv_monic

  rw [← (len K).rk_epic_seq (F.mul A (j W)).hom_epic,
      AF.map_seq, AF.map_seq, AF.map_seq, ← Mor.seq_assoc,
      ← Mor.seq_assoc, ← Mor.seq_assoc, (len K).rk_seq_monic _ k,
      ← F.mul_nat, AF.map_aid]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc (F.mul _ _).hom]
  exact h


theorem rank_before {p : Mor (X.op ⊗ₒ W.op) (Y.op ⊗ₒ W.op)} (hw : r W = 1)
    (hp : Projects (fun U : C.op => r U.unop) p (r Y) 0)
    (f : Mor (j X) A) :
    (len K).rk (F.map ((run j.op p).unop ≫ₐ (f ▷ₐ j W))) =
      min ((len K).rk (F.map f)) (r Y) := by
  let : TensorMeasured K.op :=
    { tLeft_exact := fun X => (tLeft X.unop).exact_op.mpr (tLeft_exact _)
      tRight_exact := fun X => (tRight X.unop).exact_op.mpr (tRight_exact _)
      len_tObj := fun X Y => len_tObj X.unop Y.unop
      len_tUnit' := len_tUnit K }
  rw [← len_rk_op,← len_rk_op (F.map f)]
  exact rank_after (r := fun U : C.op => r U.unop)
    j.op F.op (fun X => hm X.unop) hw hp f.op


end
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch

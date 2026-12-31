module
import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.UFrame.Moves
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.WireSys.UL

import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.ULPlan.TensorSub

/-! # Wire ultraproducts in ranked categorical ultraproducts

Given a family of models, we need not restrict the ranked categorical
ultraproduct to a new model (to objects occurring as subquotients on
wires). On wire predicates alone it already exhibits the full UL.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac
universe u
variable {I : Type u} (U : UFrame I) {N : Ac.{u}} [Tensor N]
  [Serre.Available.{u}]


section
variable {C : I → Ac.{u}} [∀ i, Abel (C i)] [∀ i, Tensor (C i)]
  [∀ i, Measured (C i)] [∀ i, TensorMeasured (C i)]

local notation "P" => U.ranked C

theorem sub_cyl (X Y Z : (P).cat) (g : ∀ i, Mor (X.rep i ⊗ₒ Y.rep i) (Z.rep i))
    (f : Mor (X ⊗ₒ Y) Z) (hf : f = (P).map _ Z g) (s : ∀ i, Sb (X.rep i)) :
    (P).sub Z (fun i => (g i).push ((tRight (Y.rep i)).sub (s i))) =
      f.push ((tRight Y).sub ((P).sub X s)) := by
  rw [hf, ← Sb.tensor_top, ← (P).sub_top Y, ← (P).sub_tensor, ← (P).sub_push]
  exact (P).sub_congr _ (fun i => congrArg (g i).push (Sb.tensor_top ..).symm)

def rankedWireUL (F : ∀ i, TFun N (C i)) (h : ∀ X, (P).ok (fun i => F i X)) :
    WireSys.UL U (fun i => (F i).wireSys) ((P).intoT F h).wireSys where
  cls {X} := (P).sub ((P).intoT F h X)
  surj {X} := by exact (P).sub_surjective ((P).intoT F h X)
  tendsto_len {X} := by exact (U.ranked_transfers C).sb ((P).intoT F h X)
  cls_top {X} := by exact (P).sub_top ((P).intoT F h X)
  cls_bot {X} := by exact (P).sub_bot ((P).intoT F h X)
  cls_sup {X} := by exact (P).sub_sup ((P).intoT F h X)
  cls_inf {X} := by exact (P).sub_inf ((P).intoT F h X)
  cls_map {X Y} f p :=
    ((P).sub_push ((P).intoT F h X) ((P).intoT F h Y) (fun i => (F i).map f) p).trans
      (congrArg (fun z => Mor.push z _) ((P).into_map (fun i => (F i).toAF) h f).symm)
  cls_pre {X Y} f p :=
    ((P).sub_pull ((P).intoT F h X) ((P).intoT F h Y) (fun i => (F i).map f) p).trans
      (congrArg (fun z => Mor.pull z _) ((P).into_map (fun i => (F i).toAF) h f).symm)
  cls_cyl Y {X} p :=
    U.sub_cyl ((P).intoT F h X) ((P).intoT F h Y) ((P).intoT F h (X ⊗ₒ Y))
      (fun i => ((F i).mul X Y).hom) (((P).intoT F h).mul X Y).hom ((P).iso_hom ..) p

end

variable {A : Ac.{u}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
  (F : TFun N A)

local notation "P" => U.ranked (fun _ => A)
local notation "D" => U.rankedDiag A

def rankedDiagWireUL :
    WireSys.UL U (fun _ => F.wireSys) (F.seq (U.rankedDiagT A)).wireSys where
  cls {X} := (P).sub (D (F X))
  surj {X} := (P).sub_surjective (D (F X))
  tendsto_len {X} := by exact (U.ranked_transfers (fun _ => A)).sb (D (F X))
  cls_top {X} := (P).sub_top (D (F X))
  cls_bot {X} := (P).sub_bot (D (F X))
  cls_sup {X} := (P).sub_sup (D (F X))
  cls_inf {X} := (P).sub_inf (D (F X))
  cls_map {X Y} f p :=
    ((P).sub_push (D (F X)) (D (F Y)) (fun _ => F.map f) p).trans
      (congrArg (fun z => Mor.push z _) (U.rankedDiag_map A (F.map f)).symm)
  cls_pre {X Y} f p :=
    ((P).sub_pull (D (F X)) (D (F Y)) (fun _ => F.map f) p).trans
      (congrArg (fun z => Mor.pull z _) (U.rankedDiag_map A (F.map f)).symm)
  cls_cyl Y {X} p :=
    U.sub_cyl (D (F X)) (D (F Y)) (D (F (X ⊗ₒ Y)))
      (fun _ => (F.mul X Y).hom) ((F.seq (U.rankedDiagT A)).mul X Y).hom (by
        change ((U.rankedDiagT A).mul _ _).hom ≫ₐ _ = _
        rw [rankedDiagT_mul, IsoA.refl_hom, Mor.aid_seq]
        exact U.rankedDiag_map ..) p

end OAI.NumberTheory.Langlands.UFrame

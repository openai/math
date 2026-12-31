module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Reel
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Joint cokernel readout -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open scoped Ac
open Simulation

variable {C D E : Ac.{0}} [Tensor C] [Tensor D] [Tensor E] [Abel E]
  (J : TFun C D) (i : TFun C E) (L : AF D E)
namespace Reel

open CategoryTheory.Langlands

variable {J i L} (r : Reel J i L) {a b : D} (f : Mor a b) {X Y : C}

def joint (x : Cast J X) :=
  bip.desc (f ▷ₐ J X) (b ◁ₐ x.f)

variable [Measured E] [TensorMeasured E]

theorem cap_ker (X : C) : (r.cap f X).ker = (L.map (f ▷ₐ J X)).range := by
  have e := (TensorExact.tRight_exact (i X)).map_exact (L.map f).exact_range
  rw [cap,Mor.ker_seq]
  erw [← e.range]
  change (r.turn b X).hom.pull (L.map f ▷ₐ i X).range = _
  rw [← (r.turn a X).hom_epic.range_seq,← r.outer,Mor.range_seq,
    (r.turn b X).hom_monic.pull_push]

theorem cost (x : Cast J X) :
    rk (r.cut f x) =
      len E (Can L f) * len E (i X) - len E (Can L (joint f x)) := by
  let p := r.cap f X ≫ₐ (r.cut f x).proj
  have ep : p.Epic := (r.cap_epic f X).seq (r.cut f x).proj_epic
  have k : p.ker = (L.map (joint f x)).range := by
    unfold p joint
    rw [Mor.ker_seq,Sb.ker_proj,cut,send,Mor.range_seq,Mor.pull_push,r.cap_ker,
      splitRange,sup_comm]
  unfold Can
  rw [eq_sub_iff_add_eq, ← k, ← (len E).rk_eq_quot_ker,
    (len E).rk_epic ep, ← TensorMeasured.len_tObj]
  exact (len E).sb_add_quot _

end Reel
end OAI.NumberTheory.Langlands.FundamentalCurve.Quill

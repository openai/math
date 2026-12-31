module

public import OAI.NumberTheory.Langlands.Recording.Tests
public import OAI.NumberTheory.Langlands.Recording.Record
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AF.SubVia
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Transport of tests to extensions -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac

section

variable {C D : Ac.{0}} [Tensor C] [Tensor D] [Abel C] [Abel D] [Measured C] [Measured D]
  {f : TFun C D} (hf : f.Scales 1)

include hf

lemma distVia {X : C} {Y : D} (e : IsoA (f X) Y) (S T : Sb X) :
    (len D).sbDist (f.subVia e S) (f.subVia e T) = (len C).sbDist S T := by
  have h (U) : (len D).sb (f.subVia e U) = (len C).sb U :=
    ((len D).sb_push_monic e.hom_monic _).trans (hf.sb_eq U)
  rw [Length.sbDist, ← hf.exact.subVia_sup, ← hf.exact.subVia_inf, h,h]
  rfl

variable {I : Type} {A : Room I C}

public lemma posVia (h : A.Pos) : (A.via f).Pos := by
  simpa [Room.Pos,Room.via,hf.len_eq]

attribute [local instance_reducible] Room.via

public lemma testVia {P : A.PairLayers Bool} {η : ℝ} {N : ℕ}
    (h : A.Test (fun i j => ((P i j).inc false).range) η N) :
    (A.via f).Test (fun i j => ((A.viaPairs P f i j).inc false).range) η N := by
  obtain ⟨B,g,hfits,⟨J,_,l,r,hJ,hg⟩,hc⟩ := h
  let u k i := f.map (l k i)
  let v k j := f.map (r k j)
  let k : (A.via f).Arr (B.via f) := ∑ a, fun i j => u a i ⊗ₐ v a j
  refine ⟨_,k,?_,⟨J,_,u,v,hJ,rfl⟩,?_⟩
  · simpa [Room.via,Room.Fits,hf.len_eq]
  intro i j
  let e : IsoA (f (A.pair i j)) ((A.via f).pair i j) := (f.mul ..).symm
  have gi : f.Carries e (f.mul ..).symm (g i j) (k i j) := by
    simp only [hg, k, Finset.sum_apply, AF.Carries, AF.map_sum, Mor.sum_seq, Mor.seq_sum]
    exact Finset.sum_congr rfl fun _ _ => f.mul_inv_nat ..
  have ii : f.subVia e ((P i j).inc false).range =
      ((A.viaPairs P f i j).inc false).range := by
    rw [AF.subVia, hf.exact.sub_range, ← Mor.range_seq]
    rfl
  dsimp only
  rw [← gi.subVia_ker hf.exact, ← ii, distVia hf, ← (len D).iso e,hf.len_eq]
  exact hc i j

end

end OAI.NumberTheory.Langlands.Recording

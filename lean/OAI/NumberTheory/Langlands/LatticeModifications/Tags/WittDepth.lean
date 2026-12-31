module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Witt
public import OAI.NumberTheory.Langlands.LatticeModifications.Perturb

import OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth.Reindex

/-! # Depth filtration on Witt frames -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K

lemma completeDepth_ideal : CompleteDepth (Witt.Frame.ideal p K) :=
  .of_real (fun _ _ => Witt.Frame.ideal_anti) (fun _ => Witt.Frame.sep)
    (fun x h => Witt.Frame.complete x (fun a => h _ _ a))

lemma completeDepth_depth : CompleteDepth (depth p K) :=
  completeDepth_ideal.scale
    (Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)))

lemma frob_mem_depth {x : R} {s : ℝ} :
    Witt.Frame.frob x ∈ depth p K (p*s) ↔ x ∈ depth p K s := by
  unfold depth
  rw [mul_div_assoc]
  exact Witt.Frame.frob_mem_ideal

variable (π : E ≃ E) (z : P.Panel → WittVector p (unitBall K))
    (hz : ∀ i, IsUnit (algebraMap (WittVector p (unitBall K)) (Witt.Frame p K) (z i)))

lemma witt_depthOK : (witt P π z hz).DepthOK (depth p K) p where
  toCompleteDepth := completeDepth_depth
  one_lt := Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)
  fw _ _ hx := frob_mem_depth.mpr hx

lemma witt_ideal_depthOK : (witt P π z hz).DepthOK (Witt.Frame.ideal p K) p where
  toCompleteDepth := completeDepth_ideal
  one_lt := Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)
  fw _ _ hx := Witt.Frame.frob_mem_ideal.mpr hx

end OAI.NumberTheory.Langlands.LatticeModifications.Tags

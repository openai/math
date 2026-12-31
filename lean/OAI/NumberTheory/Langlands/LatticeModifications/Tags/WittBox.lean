module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard

import OAI.NumberTheory.Langlands.Witt.BracketTheory
import OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth.Reindex
import Mathlib.RingTheory.Henselian

/-! # Box hypotheses on Witt lattices -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p] [CompleteSpace K]

lemma completeDepth_bracket : CompleteDepth (Witt.bracket p K) :=
  .of_real (fun _ _ => Witt.bracket_anti) (fun _ => Witt.bracket_sep)
    (fun x h => Witt.bracket_complete x (fun a => h _ _ a))

lemma completeDepth_integralDepth : CompleteDepth (integralDepth p K) :=
  completeDepth_bracket.scale
    (Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)))

variable (π : E ≃ E) (z : P.Panel → WittVector p (unitBall K))
    (hz : ∀ i, IsUnit (algebraMap (WittVector p (unitBall K)) (Witt.Frame p K) (z i)))

lemma witt_boxOK : (witt P π z hz).BoxOK (depth p K) p where
  toDepthOK := witt_depthOK ..
  base := by simp_rw [comap_depth]; exact completeDepth_integralDepth
  jac hs := by
    rw [comap_depth]
    exact isLocalHom_of_le_jacobson_bot _ (Witt.bracket_le_jacobson
      (div_pos hs (Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)))))

lemma ofTag_boxOK (z : P.Panel → Tag p K) :
    (ofTag P π z).BoxOK (depth p K) p := witt_boxOK ..

end OAI.NumberTheory.Langlands.LatticeModifications.Tags

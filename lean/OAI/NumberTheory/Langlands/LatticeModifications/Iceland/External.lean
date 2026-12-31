module

public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Externality from active admissibility
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iceland

open Law
open scoped Ac

variable [PortCriterion]
  {M A E : Ac.{0}} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
    [Tensor A] [Abel A] [Measured A] [Abel E] [Measured E]

public theorem rote_external {r : TFun M A} {F : AF A E} {d : Active F}
    (g : d.Rote r) (s : F.Scales 1) :
    r.External := by
  refine r.external_iff.mpr (PortCriterion.of_endo ((ActionA.regular A).restrict r) _
    (len A).respectsSplit ?_).realizable
  intro x n p
  have h := g (x := x) n (fun i ↦ F.map (p i))
  rw [s.len_eq] at h
  rw [Length.rk_aid]
  convert h using 1
  funext q
  rw [← s.rk_eq]
  congr 1
  unfold Active.trial Fmt.pair
  rw [AF.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Active.wr_passive, ← AF.map_seq, wr_seq_wl]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Iceland

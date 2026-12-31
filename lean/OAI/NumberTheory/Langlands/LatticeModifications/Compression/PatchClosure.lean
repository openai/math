module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PatchAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StructuralAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Shot

/-!
# Short comparisons, conclusion
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN

variable [ActAPI] [ReadAPI] [RealAPI] [StructuralAPI] [RayAPI] [ThermalAPI]
  [ReadingComparisonResults]

open Snapshot in
private lemma exists_patch : ∃ K, PatchLaws K := by
  obtain ⟨K, _, sharp⟩ := Budget.exists_order
    (Budget.eventually_fits.and (tiny_stepError.done.and tiny_bill.done)) 0
  refine ⟨K, ?_⟩
  constructor
  intro ι B _ _ _ M D m J R S L ε acc size patch H w good T x caps
  obtain ⟨b, ⟨fit, step, bill⟩, rfl, rfl⟩ := sharp acc
  obtain ⟨s⟩ := patch.shot size fit
  have := caps.le
  have := good.pos
  refine ⟨(s.cost_le good caps).trans (by gcongr), fun {u} hu j hj => ?_⟩
  exact le_trans (by gcongr) (s.lower good caps hu j hj)

public theorem patchAPI : PatchAPI := ⟨Classical.epsilon_spec exists_patch⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Compression

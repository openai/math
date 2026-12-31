module

public import OAI.NumberTheory.Langlands.Recording.FlexExtension
public import OAI.NumberTheory.Langlands.Recording.RecorderAPI
public import OAI.NumberTheory.Langlands.Recording.Shear
public import OAI.NumberTheory.Langlands.Recording.Both
import OAI.NumberTheory.Langlands.Recording.Record.RecordVia
import OAI.NumberTheory.Langlands.Recording.CheapBinary
import OAI.NumberTheory.Langlands.Recording.WireTransport
import OAI.NumberTheory.Langlands.Recording.TestVia
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.IsoA.MapNorm

/-!
# Recording binary tests

Drift bound assuming the false layers are approximately local kernel tests.
Pass to Flex, then the binary cheap parity theorem.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac

namespace Record

variable [HasMatchMotion] [HasLocalRecorder] [HasFlexExtension] [HasShear]

public theorem driftBinary {L ε : ℝ} (hL : 0 ≤ L) (he : 0 < ε) :
    ∃ η > 0, ∀ N : ℕ, ∃ δ > 0,
      ∀ {I S : Type} [Fintype I] [Finite S] {C : Ac.{0}} [Tensor C] [Abel C]
        [Measured C] [TensorMeasured C] [LengthComplete C] [QLinear C]
        {X : S → C} {p : S → Equiv.Perm I} {F : Score (Sb (bipro X))}
        {A : Room I C} {P : A.PairLayers Bool} {K : ℝ},
        SmallBattery C → F.L2 → 0 < len C (bipro X) →
        0 ≤ K → EventLoss F p K →
        2 * K * √(Fintype.card I) ≤ L → bitCost F p ≤ δ →
        A.Pos → (∀ i j, (P i j).Valid) →
        A.Test (fun i j => ((P i j).inc false).range) η N →
        Drift p P (Both.ordered p) F ε := by
  have he' := half_pos he
  obtain ⟨η,hη,h⟩ := CheapBinary.boost hL he'
  refine ⟨η,hη,?_⟩
  intro N
  obtain ⟨δ,hδ,hd⟩ := h N
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro I S _ _ C _ _ _ _ _ _ X p F A P K hs hF hx hk hl hL hb ha hp ht
  obtain ⟨D,_,_,_,_,_,_,_,f,hf⟩ := HasFlexExtension.extend hs
  have ha' := posVia hf ha
  have hp' := validViaPairs hf.exact hp
  have hc := hd p ha' hp' (testVia hf ht)
  apply (via_drift f p P hf F _ hp one_pos ε).mp
  rw [show ε = 2 * (ε/2) * 1 by ring]
  refine drift_of_cheap ?_ ?_ (hl.biproScore hf) ha' hp' _ hk one_pos he'.le (by simpa) ?_ hc
  · rw [hf.biproScore_eq, IsoA.l2_score_iff]
    exact hF.mapScore _
  · rwa [← (len D).iso (f.biproIso X),hf.len_eq]
  · rw [bitCost_biproScore _ hf one_pos]
    linarith

end Record
end OAI.NumberTheory.Langlands.Recording

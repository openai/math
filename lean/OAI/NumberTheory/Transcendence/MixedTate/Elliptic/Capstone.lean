module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theorem
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Independence
import OAI.NumberTheory.Transcendence.Shared.TatePi

public section
namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Groups

lemma ft_le : FT ≤ Fsol := le_sup_left

lemma solField_le : solField IsOneMotivic ≤ Fsol := le_sup_right

theorem PeriodTheorem.assemblyStep [CombinedInput]
    [Plane.Theory] [PlaneBridge] [NormalTheory] [EllipticClassification] :
    PeriodTheorem := by
  obtain ⟨p,hg,hp,le⟩ := CombinedInput.exists_generic
  refine IndependenceOver.of_sol hg hp (sup_le le ?_) ?_
  · exact RSys.Pred.periodField_mono (fun _ _ _ _ h => ⟨hp _ _ _ _ h.1,h.2⟩)
  · exact ft_le ((tatePeriod_mem_iff_pi _).mpr (CombinedInput.mem (.inl (.inl ()))))

theorem CombinedElliptic.assemblyStep [CombinedInput] (period : PeriodTheorem) :
    CombinedElliptic :=
  IndependenceOver.combined period CombinedInput.independent
    (fun i => ft_le (CombinedInput.mem i))

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

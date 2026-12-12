module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.InertialLift
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.IntegralLift

/-!
# The local lifting theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open J Deep

open scoped Arith.Local

theorem LocalTheorem.assemblyStep :
    BoundaryToolkit → PotentialMonodromy → IntegralEnhancement → BCFixed → LocalTheorem := by
  intro tk pmt enh fix F _ n _ _ X ρ G μ z c μ' setup ac good _ _ lift
  have hc := BoundaryToolkit.generic good
  obtain ⟨K₀,h₀,f,fixes⟩ := exists_fixesLiftData hc F μ' z
  refine ⟨K₀,h₀,f,fun K _ h => ⟨?_,?_⟩⟩
  · intro p r hr
    obtain ⟨W,-⟩ := mk_package setup hc lift (f.trans h) (fixes _ h)
      (p := p) (fun σ => ⟨r σ, hr.mem _, hr.projects _⟩) (fun _ => FontaineBase.root p _)
    exact W.potential_of_package pmt fix r hr
  · obtain ⟨N,bound⟩ := ac_Z ac z
    obtain ⟨M,large⟩ := enhance_lift enh hc N
    refine ⟨M, fun L => ?_⟩
    filter_upwards [bound,large L] with p scaled improve star
    choose e he using scaled
    obtain ⟨W,rfl,eq⟩ := mk_package setup hc lift (f.trans h) (fixes _ h) star e
    have both ι := improve _ _ (W.mem ι) (W.enlarge_st ι pmt)
      ((eq ι).symm ▸ he ι)
    exact W.good_of_package fix (fun ι => (both ι).1) (fun ι => (both ι).2) star

end OAI.NumberTheory.Transcendence.MumfordTate.JLift

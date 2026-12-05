module

public import OAI.Yamabe.Continuation.VanishingCriterion
public import OAI.Yamabe.Cohomology.HomotopyInvariance

namespace OAI

open Yamabe.Cohomology.AlexanderSpanier
open scoped ContinuousMap

set_option autoImplicit false

public section
namespace Yamabe.Continuation.RationalCohomology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem CohomologyEquiv.of_homotopic {f g : C(X,Y)} (he : f.Homotopic g)
    (h : CohomologyEquiv g) : CohomologyEquiv f := by
  apply cohomologyEquiv_of_pull
  · intro n a ha h0
    exact h.pull_injective ha ((cochainComplex Y).classHasDegree_zero _) (by rw [← H.pull_homotopic he, h0, map_zero])
  · intro n a ha
    obtain ⟨b,_,hb⟩ := h.pull_surjective ha
    exact ⟨b,(H.pull_homotopic he b).trans hb⟩

theorem cohomologyEquiv_homotopyEquiv (e : X ≃ₕ Y) : CohomologyEquiv e :=
  cohomologyEquiv_of_inverse e.continuous e.symm.continuous
    (CohomologyEquiv.of_homotopic e.left_inv cohomologyEquiv_id)
    (CohomologyEquiv.of_homotopic e.right_inv cohomologyEquiv_id)

theorem Acyclic.of_homotopyEquiv (e : X ≃ₕ Y) : Acyclic Y → Acyclic X :=
  (cohomologyEquiv_homotopyEquiv e).acyclic_iff.mpr

variable (X Y)

theorem acyclic_contractible [ContractibleSpace X] : Acyclic X := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact Acyclic.of_homotopyEquiv e acyclic_unit

theorem cohomologyEquiv_fst_contractible [ContractibleSpace Y] : CohomologyEquiv
    (Prod.fst : X × Y → X) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Y
  exact (cohomologyEquiv_homeomorph (Homeomorph.prodUnique X Unit)).comp
    (cohomologyEquiv_homotopyEquiv ((ContinuousMap.HomotopyEquiv.refl X).prodCongr e))

theorem cohomologyEquiv_snd_contractible [ContractibleSpace X] : CohomologyEquiv
    (Prod.snd : X × Y → Y) :=
  (cohomologyEquiv_fst_contractible Y X).comp (cohomologyEquiv_homeomorph (Homeomorph.prodComm X Y))

end Yamabe.Continuation.RationalCohomology
end

end OAI

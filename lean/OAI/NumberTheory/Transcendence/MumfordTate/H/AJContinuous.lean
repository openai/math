module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSpace
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Continuous actions

For the coefficient modules in P1 §H-AJ.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

namespace ContinuousH1

variable {R : Type*} [CommRing R] [TopologicalSpace R]
  {G : Type*} [Group G] [TopologicalSpace G] {M : Type*} [AddCommGroup M] [Module R M]

/-- Continuity of action on coefficients, module topology. -/
def ContinuousAction (ρ : Representation R G M) : Prop :=
  letI := moduleTopology R M
  Continuous (fun x : G × M => ρ x.1 x.2)

lemma ContinuousOrbits.action [Module.Finite R M] [IsTopologicalRing R]
    {ρ : Representation R G M} (h : ContinuousOrbits ρ) :
    ContinuousAction ρ := by
  let := moduleTopology R M
  have := ModuleTopology.continuousAdd R M
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R M
  apply ((IsOpenQuotientMap.id (X := G)).prodMap
    (IsModuleTopology.isOpenQuotientMap_of_surjective hf)).isQuotientMap.continuous_iff.mpr
  have cont : Continuous (fun x : G × (Fin n → R) =>
      ∑ i, x.2 i • ρ x.1 (f (Pi.single i 1))) :=
    continuous_finsetSum _ fun i _ =>
      (continuous_apply i |>.comp continuous_snd).smul ((MContinuous.iff.mp (h _)).comp continuous_fst)
  apply cont.congr
  intro x
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, ← map_smul, ← map_sum]
  congr 2
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

end ContinuousH1

namespace MumfordTate.H.AJ.EtSpace

open ContinuousH1

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {p : Nat.Primes}

/-- Properties of étale coefficients in AJ. -/
structure Nice (B : EtSpace Γ p) : Prop where
  finiteM : Module.Finite ℤ_[p] B.M
  finite : Module.Finite ℤ_[p] B.Λ
  finiteQ : Module.Finite ℚ_[p] B.Q
  continuous : ContinuousAction B.ρΛ
  continuousQ : ContinuousAction B.ρQ

lemma Good.nice {B : EtSpace Γ p} (h : B.Good)
    (m : Module.Finite ℤ_[p] B.M) :
    B.Nice :=
  haveI := h.finite
  ⟨m, this, inferInstance, h.continuous.action, h.continuousQ.action⟩

end MumfordTate.H.AJ.EtSpace

end OAI.NumberTheory.Transcendence

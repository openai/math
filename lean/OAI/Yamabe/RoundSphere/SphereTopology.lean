module

public import OAI.Yamabe.RoundSphere.Spherical
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import OAI.Yamabe.RoundSphere.RadialSegments

namespace OAI

public section
namespace Yamabe.RoundSphere.DiffeomorphicSphere
open Manifolds

variable {X : Type} [TopologicalSpace X] [Space X]

theorem compactSpace (h : DiffeomorphicSphere X) : CompactSpace X := by
  obtain ⟨e,_⟩ := h
  exact e.symm.compactSpace

theorem t2Space (h : DiffeomorphicSphere X) : T2Space X := by
  obtain ⟨e,_⟩ := h
  exact e.symm.t2Space

theorem secondCountableTopology (h : DiffeomorphicSphere X) : SecondCountableTopology X := by
  obtain ⟨e,_⟩ := h
  exact e.secondCountableTopology

theorem nontrivial (h : DiffeomorphicSphere X) : Nontrivial X := by
  obtain ⟨e,_⟩ := h
  have : Nontrivial S4 := sphere_nontrivial
  exact e.surjective.nontrivial

theorem simplyConnectedSpace (h : DiffeomorphicSphere X) : SimplyConnectedSpace X := by
  obtain ⟨e,_⟩ := h
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr
    (sphere_simplyConnected (by simp [R5]))

end Yamabe.RoundSphere.DiffeomorphicSphere

end

end OAI

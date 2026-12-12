module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate

/-!
# Archimedean comparison

An assertion for an archimedean realization system over a subfield K of qbar.
See also `HComparison`, a shorter assertion specific to K = qbar.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open MumfordTate Matrix

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

structure ArchComparison (X : RSys K HT n) : Prop where
  weights : X.GoodWeights id
  polarizable {w : ℤ} (hw : X.PureWeight id w) :
    X.Polarizable weilParam ((archTate K).linePow (-w))
  mt_eq : X.mt id = zIdentityComponent X.group
  generic : X.Generic
  twists {g} (hg : g ∈ X.group) (τ : GalC) : g⁻¹ * twist τ g ∈ X.mt id
  group_eq_of_qbar : K = qbar → X.group = X.mt id

namespace ArchComparison

lemma mhs {X : RSys K HT n} (h : X.ArchComparison) : X.IsMHS id :=
  h.weights.mhs

lemma hComparison {X : HSys n} (h : X.ArchComparison) : X.HComparison where
  mhs := h.mhs
  group_eq := h.group_eq_of_qbar rfl
  generic := h.generic

end ArchComparison
end OAI.NumberTheory.Transcendence.Groups.RSys

module

public import OAI.NumberTheory.Langlands.CompactURep
public import OAI.NumberTheory.Langlands.HilbRep.CompactOp
public import OAI.NumberTheory.Langlands.HilbRepCore

/-!
# Peter-Weyl operators (definitions)

For a Hilbert representation of a compact topological group, or the restriction of a
representation to a compact subgroup. We don't require unitarity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {K : Type*} [Group K] [TopologicalSpace K] (π : HilbRep K)

/-- Character projector onto the τ-isotypic vectors. -/
def proj (τ : UDual K) : π →L[ℂ] π :=
  π.compactOp (fun k => τ.dim * (starRingEnd ℂ) (τ.char k))

/-- Matrix units, row i column j. -/
def matrixUnit (τ : UDual K) (i j : Fin τ.dim) : π →L[ℂ] π :=
  π.compactOp (fun k => τ.dim * (starRingEnd ℂ) (τ.coeff i j k))

/-- Finite multiplicity of each isotypic component. -/
def Admissible : Prop :=
  ∀ τ : UDual K, FiniteDimensional ℂ (π.proj τ).range

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

lemma proj_apply (τ : UDual K) (x : π) :
    π.proj τ x = ∫ k, (τ.dim * (starRingEnd ℂ) (τ.char k)) • π.ρ k x ∂haarProb K :=
  π.compactOp_apply (continuous_const.mul τ.urep.continuous_char.star) x

lemma matrixUnit_apply (τ : UDual K) (i j : Fin τ.dim) (x : π) :
    π.matrixUnit τ i j x =
      ∫ k, (τ.dim * (starRingEnd ℂ) (τ.coeff i j k)) • π.ρ k x ∂haarProb K :=
  π.compactOp_apply (continuous_const.mul (τ.coeff i j).continuous.star) x

end OAI.NumberTheory.Langlands.HilbRep

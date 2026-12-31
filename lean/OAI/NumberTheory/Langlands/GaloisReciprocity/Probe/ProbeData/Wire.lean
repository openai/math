module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Wave
public import OAI.LinearAlgebra.Langlands.MatrixTape.Rep
public import Mathlib.Topology.Instances.Matrix

/-!
# Physical model of probe coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

open LinearAlgebra.Langlands.MatrixTape

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}

/-- Block representation and primitive coefficients (α column, β row)
on a chosen lattice, simultaneously for both signs. -/
structure Wire (d : ProbeData ι S) (L : Type) [Semiring L] where
  rho : S →* Blocks d.size L
  α : Bool → S → d.I ⊕ d.J → L
  β : Bool → S → d.I ⊕ d.J → L

namespace Wire

open LinearAlgebra.Langlands

variable {d : ProbeData ι S} {L : Type}

/-- Map a wire to another coefficient ring. -/
def map {F : Type} [Semiring L] [Semiring F] (w : d.Wire L) (σ : L →+* F) :
    d.Wire F where
  rho := MatrixTape.map σ w.rho
  α b g i := σ (w.α b g i)
  β b g i := σ (w.β b g i)

variable [NormedField L]

/-- Valid physical model under an isometric embedding `σ`. -/
structure Valid (w : d.Wire L) (σ : L →+* QpBar ℓ) : Prop where
  isometry : Isometry σ
  integral : Integral w.rho
  continuous : Continuous w.rho
  basis i : ∃ e : Module.Basis (Fin (d.size i)) (QpBar ℓ) (d.V i),
      ∀ g, LinearMap.toMatrix e e ((d.V i).ρ g) = blocksMap σ (w.rho g) i
  col b g i : ι (σ (w.α b g i)) = d.coldCoeff b g i
  row b g i : ι (σ (w.β b g i)) = d.hotCoeff b g i

end Wire
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

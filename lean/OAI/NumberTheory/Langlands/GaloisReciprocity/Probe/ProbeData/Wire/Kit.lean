module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Initial
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Promise

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire

open LinearAlgebra.Langlands.MatrixTape Annuli

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}
  {d : ProbeData ι S} {L : Type}
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

/-- A finite set of frames with pricing promises. The left coefficient-field
action, right translation and prolongation can all vary. Column/row generated
with coefficients frozen at the initial label. -/
structure Kit [Pricer] (w : d.Wire L) (hs : Split S ℓ)
    (F : Set (Frame ℓ d.size L)) (c : ℕ) : Prop where
  finite : F.Finite
  basic : ∀ f ∈ F, f.Basic
  promise : ∀ f ∈ F, f.Promise d.k d.sharp c
  adapts (α : ClosureHom ℚ ℚ_[ℓ]) (p : Bool) (g : S) :
    ∃ f ∈ F, ∃ u : Post d.size L, Isometry u ∧ ∀ τ,
      col (w.α p g) (w.rho (hs.loc α τ * g)) = f.hidden u τ ∧
      row (w.β p g) (w.rho (hs.loc α τ * g)⁻¹) = f.exposed u τ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire

module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Result

/-! Compact dual charts and orbit geometry: assembly nodes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Analytic Exponential.Siegel Groups Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

/-- Compact dual identification, in the adapted symplectic representation. -/
class FlagClosureTheory : Prop where
  closed {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} {τ : Mat g}
      (hs : SymGroup H τ) (a) : ZClosed (Flags.orbit a H τ)
  subset {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} {τ : Mat g}
      (hs : SymGroup H τ) : loc (lieLoc H) ⊆ Flags.orbit 1 H τ
  germ {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} {τ : Mat g}
      (hs : SymGroup H τ) :
      ∀ᶠ z in 𝓝 τ, z ∈ loc (lieLoc H) ↔ z ∈ Flags.orbit 1 H τ

class CellTheory : Prop where
  tower {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} {τ : Mat g}
      (hs : SymGroup H τ)
      {ι : Type} [Fintype ι] (f : (ι → ℂ) → Dom (lieLoc H))
      (hf : HolIsoAt f 0) (hf0 : (f 0).val = τ)
      (E : IntermediateField qbar ℂ)
      (horb : ∀ r, OrbitResult E (symMT τ) (invJet f r)) :
      Tower E (mtDim τ) (effective H τ) (fun r => jetField (invJet f r))

end OAI.NumberTheory.Transcendence.MixedTate.Jets

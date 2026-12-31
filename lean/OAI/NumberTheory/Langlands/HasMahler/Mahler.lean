module

public import OAI.NumberTheory.Langlands.MGL.Split

/-!
# Adelic Mahler criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

open Matrix

class HasMahler : Prop where
  /-- A set of adelic lattices is relatively compact modulo rational
  points if determinant modulus stays bounded above and below and
  nonzero vectors uniformly avoid a neighborhood of zero. Column version. -/
  compact_columns {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    {U : Set (Fin n → Adele F)} (hU : U ∈ 𝓝 0) (R : ℝ) :
    ∃ K : Set (MGL n (Adele F)), IsCompact K ∧ ∀ g : MGL n (Adele F),
      |(logDet g).toAdd| ≤ R →
      (∀ x : Fin n → F, x ≠ 0 → (g⁻¹).val *ᵥ (algebraMap F (Adele F) ∘ x) ∉ U) →
      ∃ γ : MGL n F, rat γ * g ∈ K

end OAI.NumberTheory.Langlands

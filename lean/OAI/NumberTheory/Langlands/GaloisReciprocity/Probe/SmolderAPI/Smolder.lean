module

public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import OAI.NumberTheory.Langlands.FRep.Defs
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.LieTheory.Langlands.EndExp

/-!
# Weak monodromy input

Only an eventual identity on inertia, no WD identification needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open LieTheory.Langlands
open Filter Topology

class SmolderAPI : Prop where
  near (q ℓ : ℕ) [Fact q.Prime] [Fact ℓ.Prime] (hne : q ≠ ℓ) :
    ∃ t : AbsGal.inertia ℚ_[q] → QpBar ℓ,
      (∀ g, g.val ∈ AbsGal.wild ℚ_[q] → t g = 0) ∧
      ∀ X : FRep (QpBar ℓ) (AbsGal ℚ_[q]), X.IsContinuous →
        ∃ N : Module.End (QpBar ℓ) X, IsNilpotent N ∧
          ∀ᶠ g : AbsGal.inertia ℚ_[q] in 𝓝 1, X.ρ g = endExp (t g • N)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plinth.Grille
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead

/-!
# A germ subfamily of test sites

Region very close to a specified relative depth, where all coordinate
depths are attained.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MGL Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}

namespace Plinth
variable {v : I → Venue l y} {k : ℕ} (X : Plinth v k)

/-- Arbitrarily small radii; in physical depth units. -/
def germs (β : I → ℝ) (z : S.clock.Osc → ℝ) (radius : I → ℝ) : X.Regions :=
  fun i => {y | ∃ r ∈ X.root i, ∃ d ∈ Set.Icc (X.base + β i • z)
    (X.base + β i • z + fun _ => radius i),
    (∀ j, ∃ s : ℚ, d j = Real.log p * s) ∧ r.ExactDepth y d}

lemma germs_subset (β z radius i) : X.germs β z radius i ⊆ X.tower β z i := by
  rintro y ⟨r,hr,d,hd,_,hy⟩
  exact ⟨_, hr, r.antitone_shell hd.1 hy.mem⟩

def NoHoles (U : UFrame I) (β : I → ℝ) (D : X.Regions → ℝ → Prop) : Prop :=
  ∀ z ∈ X.cone, ∀ radius, (∀ᶠ i in U.f, 0 < radius i) →
    ∀ h, D (X.germs β z radius) h → D (X.tower β z) h

end Plinth
end OAI.NumberTheory.Langlands.LatticeModifications

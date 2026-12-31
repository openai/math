module
public import OAI.NumberTheory.Langlands.BTDefs

/-!
# Reaching into a contact endpoint: algebra in section orientation

A path L(j,t) of tested sublattices in M gives decreasing slit lattices
at each aperture. In Paper 04, M is the product section baseline charged
a shallow cost in a root slot; L prices contact offers, terminal depth t,
aperture j, on one regular mask in the link. Positive shift means moving
upward to a *larger* lattice.

Here we don't restrict j a priori (even an over-expensive contact test makes
sense); later pressure hypotheses are local in j.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane
noncomputable section

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]

/-- Elementary clipping axioms for a path of contact demands. -/
structure Reach (M : Λ) (L : ℝ → ℝ → Λ) : Prop where
  zero (t : ℝ) (ht : 0 ≤ t) : L 0 t = M
  clip ⦃i j t : ℝ⦄ : 0 ≤ i → i ≤ j → 0 ≤ t →
    M ⊓ shift (L j t) ((j-i)*t) = L i t
  nest ⦃j s t : ℝ⦄ : 0 ≤ j → 0 ≤ s → s ≤ t → L j t ≤ L j s

/-- The kernel lattice at width x, touched deeper and deeper. -/
def slit (M : Λ) (L : ℝ → ℝ → Λ) (j x : ℝ) : Λ :=
  letI : Nonempty Λ := ⟨M⟩
  Classical.epsilon fun u => IsGLB (Set.range fun t => L j (max t 0) ⊔ shift M (-x)) u

/-- Saturated kernel lattices at all nonnegative widths. -/
structure Slit (M : Λ) (K : ℝ → Λ) : Prop where
  zero : K 0 = M
  short ⦃a b : ℝ⦄ : 0 ≤ a → a ≤ b → K b ⊔ shift M (-a) = K a
  delay ⦃a c : ℝ⦄ : 0 ≤ a → 0 ≤ c → K (a+c) ⊓ shift M (-c) = shift (K a) (-c)

/-- Colength rate of a slit. -/
def size (M : Λ) (K : ℝ → Λ) : ℝ := gap M (K 1)

end
end OAI.NumberTheory.Langlands.LatticeModifications.Pane

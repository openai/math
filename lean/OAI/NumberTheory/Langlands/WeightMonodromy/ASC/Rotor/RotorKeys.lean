module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Recipe

/-!
# Additive readings of a recipe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

variable {G I : Type} (r : Recipe G I)

/-- Sensed register. Same alphabet as Hot. -/
abbrev hub : ALab finiteKit := .ofFinite (r.Y → ZMod r.Q)

/-- High phase register. -/
abbrev tip (i : I) : ALab finiteKit := .ofFinite (Fin (r.d i) → ZMod r.Q)

/-- Additive map for low winding. -/
def root (g : G) : hub r →+ hub r := (r.M g).toAddMonoidHom

/-- Additive map for high winding. -/
def far (i : I) (g : G) : hub r →+ tip r i := (r.mix i).comp (root r g)

/-- Base conditions: both additive registers live mod ℓ^n and are nontrivial. -/
structure Live (ℓ n : ℕ) : Prop where
  n_pos : 0 < n
  kill (x : hub r) : ℓ^n • x = 0
  kill_tip (i : I) (x : tip r i) : ℓ^n • x = 0
  card : 1 < Nat.card (hub r)
  card_tip (i : I) : 1 < Nat.card (tip r i)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

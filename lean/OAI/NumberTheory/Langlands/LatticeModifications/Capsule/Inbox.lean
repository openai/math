module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule
public import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Capsule pressure in recession

Pulse core for positive words: validity against sparse assays.
Tests at one year may depend on a tier index (e.g., poses on compact markings).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open Filter Ordinary Topology

variable [GenericKit.{0}]
  {I : Type*} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type*} (c : Capsule C sites)

abbrev Cuts (i) := Sb (gen (C i) (c.bundle i))

def inbox (ok : ℕ → ∀ i, sites i → Prop) (i : I) (n : ℕ) : Set (c.Cuts i) :=
  c.cut i '' {x | ok n i x}

/-- The sparsity inequalities of the ordinary assay. -/
structure Paid (U : UFrame I) (ok : ℕ → ∀ i, sites i → Prop) (v : ℝ) : Prop where
  upper : Upper U c.mass c.unit v (c.inbox ok)
  lower : Lower U c.mass c.unit v (c.inbox ok)

/-- Capture with expected rank. -/
abbrev Award (U : UFrame I) (ok : ℕ → ∀ i, sites i → Prop) (v : ℝ) :=
  Ordinary.Valid U c.mass c.unit v (c.inbox ok)

end Capsule


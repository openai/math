module

public import OAI.NumberTheory.Langlands.BlochKato.Theater.Defs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Beam
public import OAI.ArithmeticGeometry.Langlands.Marker.Tag.TagTone
public import OAI.NumberTheory.Langlands.Origins

/-!
# Spotlight

Per-width price guarantee. Seam from the arithmetic square and
local price construction to P8 comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open LinearAlgebra.Langlands.MatrixTape BlochKato

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {S : Roll K}

namespace Glimmer

variable {D : Hub} (b : Glimmer D) {n : ℕ}

abbrev lab (n : ℕ) := Lab.ofFinite (Shape b.d → D.W n)

/-- Profiled relative script on the mask. -/
structure Shines (s : Script (C.surface S n).D (b.lab n)) : Prop where
  valid : s.Valid
  only : s.relOnly = s
  on {z g} : C.record n z = (C.F n).proj (g : b.J) →
    s.rel z = (b.tag n g).tone (b.dose g z.1.toAdd / √2)
  off {z} : C.dye n (C.record n z) ≠ 1 → s.rel z = 0

end Glimmer

variable [Annuli.Pricer]

/-- Engine price criterion. -/
def Paid (D : Hub) {n : ℕ} (E : Engine (C.surface S n)) : Prop :=
  0 < n → ∀ b : Glimmer D, b.Valid → b.Descends C.mask (C.F n) n →
    ∃ s, b.Shines s ∧ -b.budget ≤ E.pay ⟨s,0⟩

variable [Stabilizers K]

/-- Every good reel has a good theater, paid. -/

def Spotlight (O : Origins K) (S : Roll K) : Prop :=
  ∀ C : Reel K, C.Realizes O → ∀ D : Hub, C.Quality D.ℓ →
    ∃ R : Theater C S, R.Good D 1 ∧ ∀ n, Paid D (R n)

end OAI.NumberTheory.Langlands.GaloisReciprocity

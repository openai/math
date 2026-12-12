module

public import OAI.NumberTheory.Transcendence.Geo.PD.Defs
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
public import OAI.NumberTheory.Transcendence.Geo.An.Set
public import OAI.NumberTheory.Transcendence.Geo.Betti.Theta

/-! # Orientation class for smooth pairs

Transport of the complex orientation class of the analytic closed
subset. For properties (using topological purity), see ThomAPI.
-/

@[expose] public section
noncomputable section

open CategoryTheory Set OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {D U X : SFT S} {i : D ⟶ X} {j : U ⟶ X} {r : ℕ}

def TruePair.supportEquiv (h : TruePair i j) (s : S.pt ℂ) (R : Type) [Ring R] (n : ℤ) :
    subH R (Set.range (i.an s))ᶜ n ≃ₗ[R] relCohom R (j.an s) n :=
  have := h.closed
  have := h.openImm
  subEquiv R _ _ (j.isEmbedding_an s) (by rw [j.range_an, h.range, i.range_an]; rfl) n

/-- Orientation (Thom) class with support on the closed subscheme. -/
def ThomPair.theta (h : ThomPair i j r) (s : S.pt ℂ) (R : Type) [CommRing R] :
    relCohom R (j.an s) (2*r) :=
  h.toTruePair.supportEquiv s R _ (Betti.theta R r _)

end AlgebraicGeometry.SFT

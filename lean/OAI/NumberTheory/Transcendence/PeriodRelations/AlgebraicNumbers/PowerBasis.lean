module

public import OAI.NumberTheory.Transcendence.Arith.Galois

/-! # Power basis encodings and finite Galois data
Codec meanings independent of any particular computability model. External
algorithm statements use token conventions coupled to these meanings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers

open Polynomial IntermediateField

/-- Positions: ascending order of powers. -/
def coeffList (f : Polynomial ℚ) : List ℚ :=
  (List.range (f.natDegree+1)).map f.coeff

/-- Lower re, upper re, lower im, upper im. -/
abbrev Box := ℚ × ℚ × ℚ × ℚ

def Inside (z : ℂ) (box : Box) : Prop :=
  let (rl,rh,il,ih) := box
  rl < z.re ∧ z.re < rh ∧ il < z.im ∧ z.im < ih

/-- Dense defining irreducible polynomial (not required monic) plus
isolating open box. -/
def BoxCode (z : ℂ) (code : List ℚ × Box) : Prop :=
  ∃ f : Polynomial ℚ, coeffList f = code.1 ∧ Irreducible f ∧
    ∀ w : ℂ, (aeval w f = 0 ∧ Inside w code.2) ↔ w = z

/-- Coordinates in a specified power basis (for algebraic θ). -/
def Coord (θ z : ℂ) (cs : List ℚ) : Prop :=
  cs.length = (minpoly ℚ θ).natDegree ∧
    z = ∑ i ∈ Finset.range cs.length, (cs[i]?.getD 0 : ℚ) * θ^i

universe u
variable (K : IntermediateField ℚ ℂ) {A : Type u}

/-- A function on the absolute Galois group, exhibited as a table on a finite
Galois quotient. Record a primitive element θ (over ℚ); use its images to
index all automorphisms over K of the extension. -/
structure GalTable (f : GK K → A) (θ : qbar) (rows : Finset (qbar × A)) : Prop where
  le : K ≤ ℚ⟮(θ : ℂ)⟯
  normal (σ : GK K) : (σ.val θ : ℂ) ∈ ℚ⟮(θ : ℂ)⟯
  table : (rows : Set _) = Set.range (fun σ : GK K => (σ.val θ, f σ))
  factors (σ τ : GK K) : σ.val θ = τ.val θ → f σ = f τ

end OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers

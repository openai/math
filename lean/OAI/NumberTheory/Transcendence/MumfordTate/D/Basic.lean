module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs

/-!
# De Rham rigidity

Paths to paper 1 thm:D and related results. We prove a strengthened version
`Rigid` (using ultrafilters), as well as `ThmD` (both assertions in the paper).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Filter Topology Asymptotics Groups MumfordTate

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

/-- Strengthening of paper 1 thm:D, using ultrafilters. -/
structure Groups.RSys.Rigid (X : Sys K n) : Prop where
  ultra (U : Ultrafilter ℕ) (B : ℕ → ℝ) (ht : Tendsto B U atTop) (f : ℕ → n → ℂ)
      (hr : ∀ j, IsRationalPoint K (f j))
      (hh : ∀ i, (fun j ↦ Arith.height (f j i)) =O[↑U] B) :
    ∃ W : Submodule ℂ (n → ℂ),
      DefinedOver ℚ (W : Set (n → ℂ)) ∧
      (∀ ℓ σ, ∀ v ∈ W, (X.rho ℓ σ).val *ᵥ v ∈ W) ∧
      (∀ v, IsRationalPoint ℚ v → (v ∈ W ↔
        ∀ c : ℝ, ∀ᶠ j in (U : Filter ℕ), ‖f j ⬝ᵥ (X.P.val *ᵥ v)‖ ≤ Real.exp (-c * B j)))

namespace MumfordTate.D

def AllRigid (geo : GeoPred) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] ⦃n⦄ [DecidableEq n] [Fintype n]
    (X : Sys K n), geo K X → X.Rigid

/-!
`zClosure (Set.range (X.rho ℓ))` is the algebraic monodromy over ℂ for any ℓ.
The predicate below expresses stability under it, i.e. stability of complexification.
-/

/-- View a rational vector over ℂ. -/
def ofRat {ι : Type} (v : ι → ℚ) : ι → ℂ := fun i => (v i : ℂ)

/-- The given rational set forms a rational subspace stable under
algebraic monodromy (each ℓ). -/
def IsStable (X : Sys K n) (s : Set (n → ℚ)) : Prop :=
  (∃ W : Submodule ℚ (n → ℚ), (W : Set (n → ℚ)) = s) ∧
  ∀ ℓ, ∀ g ∈ zClosure (Set.range (X.rho ℓ)),
    ∀ v ∈ Submodule.span ℂ (ofRat '' s), g.val *ᵥ v ∈ Submodule.span ℂ (ofRat '' s)

/-- Scaled minus log modulus for positive B. -/
def rate (B : ℝ) (z : ℂ) : EReal :=
  if z = 0 then ⊤ else ((-B⁻¹ * Real.log ‖z‖ : ℝ) : EReal)

/-- thm:D (paper 1) for this realization system. -/
structure ThmD (X : Sys K n) : Prop where
  fixed (f : n → ℂ) (hf : ∀ i, f i ∈ K) :
    IsStable X {v | f ⬝ᵥ (X.P.val *ᵥ ofRat v) = 0}
  varying (B : ℕ → ℝ) (hB : Tendsto B atTop atTop)
      (f : ℕ → n → ℂ) (hf : ∀ j i, f j i ∈ K)
      (hh : ∀ i, (fun j ↦ Arith.height (f j i)) =O[atTop] B)
      (a : (n → ℚ) → EReal)
      (ha : ∀ v, Tendsto
        (fun j ↦ rate (B j) (f j ⬝ᵥ (X.P.val *ᵥ ofRat v))) atTop (𝓝 (a v))) :
    IsStable X {v | a v = ⊤}

def AllThmD (geo : GeoPred) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] ⦃n⦄ [DecidableEq n] [Fintype n]
    (X : Sys K n), geo K X → ThmD X

end MumfordTate.D
end OAI.NumberTheory.Transcendence

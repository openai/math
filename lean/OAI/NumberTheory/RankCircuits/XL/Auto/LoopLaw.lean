module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Gamma
public import OAI.NumberTheory.RankCircuits.XL.Auto.Line
public import OAI.NumberTheory.RankCircuits.XL.Auto.Divs

/-!
# The loops hypothesis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

/-- Parabolic character on principal congruence group. Values away
from the group are don't-care. -/
structure Par (N : ℕ) {W : Type*} [AddCommGroup W] (f : QG → W) : Prop where
  mul : ∀ γ ∈ GammaQ N, ∀ δ ∈ GammaQ N, f (γ * δ) = f γ + f δ
  vanishes : ∀ γ ∈ GammaQ N, ∀ x : P, γ • x = x → f γ = 0

/-- Equality of germs at 1 in the congruence topology. -/
abbrev GermEq {W : Type*} (f g : QG → W) :=
  Filter.EventuallyEq congrFilter f g

/-- Loops hypothesis on a relation to parabolic characters.

* Restriction to a deeper principal congruence group does not change the class.
* The relation induces an equivariant linear bijection with parabolic germs.

No Hecke compatibility is required: it comes along via smooth sections.
-/
structure LoopLaw (p : Primes)
    {V : Type*} [AddCommGroup V] [DistribMulAction QG V] [Module ℤ_[p] V]
    (loop : V → (QG → Divs p) → Prop) : Prop where
  total (v : V) : ∃ N, N ≠ 0 ∧ ∃ f, Par N f ∧ loop v f
  surj {N : ℕ} : N ≠ 0 → ∀ f, Par N f → ∃ v, loop v f
  congr : ∀ {v f g}, loop v f → GermEq f g → loop v g
  unique : ∀ {v f w g}, loop v f → loop w g → (v = w ↔ GermEq f g)

  add : ∀ {v f w g}, loop v f → loop w g → loop (v+w) (f+g)
  smul : ∀ {v f}, loop v f → ∀ r : ℤ_[p], loop (r • v) (r • f)
  shift : ∀ {v f}, loop v f → ∀ γ : QG, loop (γ • v) (fun x => f (γ⁻¹ * x * γ))

end OAI.NumberTheory.RankCircuits.XL.Auto

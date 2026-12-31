module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.WordDim

/-!
# Laws for stamped weights

Statements at a fixed chamber. A geometry module provides the criteria
for usability. `State` specifies statements on the run function itself,
without inject or rotations; thus only base BM theory is required.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WTProgram

open AG Lab Filter Topology
variable {R : Roster} {S : Shape R}

/-- Chamber data are parameters. -/
structure State [BM (Space R.k)] [WTProgram R]
    (A : Ordnance S) {σ : Type} [Finite σ] (d : Dial S σ)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ) : Prop where
  /-- Vanishes on the wrong homological grades. -/
  grade {n : ℤ} (hne : n ≠ (wordDim (S.profile i).word : ℤ) + (∑ u, e u : ℕ) - j)
      {z} (hz : z ∈ MarkCH.grade A.D.wtRep (S.profile i).word n)
      {μ} (hμ : (A.alcove d).Trusted μ) :
    run A d i j e μ z = 0
  /-- Auxiliary hyperplane powers truncate. -/
  high (u) (h : (S.profile i).dim u < e u)
      {μ} (hμ : (A.alcove d).Trusted μ) :
    run A d i j e μ = 0
  /-- Bound with right scaling exponent, uniform over all stamps
  satisfying the specified price assumptions. -/
  bound (z) (T : Tariff) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃μ y m r⦄, (A.alcove d).Trusted μ → μ.Affords T y m →
      0 < r → (∀ u, r ≤ y u) →
        ‖run A d i j e μ z‖ ≤ C * m / r ^ j
  linear (a b : ℂ)
      {μ ν ω} (hμ : (A.alcove d).Trusted μ)
      (hν : (A.alcove d).Trusted ν) (hω : (A.alcove d).Trusted ω)
      (h : ∀ x s, (A.alcove d).shelf.Domain x s →
        μ x s = a * ν x s + b * ω x s) (z) :
    run A d i j e μ z = a * run A d i j e ν z + b * run A d i j e ω z
  /-- Continuity in a bounded family, tested against the values on eligible
  scripts. -/
  tendsto (z) (T : Tariff) (y : σ → ℝ) (hy : (orthant σ).Pos y) (m : ℝ)
      {I : Type} (l : Filter I) {μ} (hμ : (A.alcove d).Trusted μ)
      {ν : I → (A.alcove d).Stamp}
      (hν : ∀ᶠ k in l, (A.alcove d).Trusted (ν k) ∧ (ν k).Affords T y m)
      (h : ∀ x s, (A.alcove d).shelf.Domain x s →
        Tendsto (fun k => ν k x s) l (𝓝 (μ x s))) :
    Tendsto (fun k => run A d i j e (ν k) z) l (𝓝 (run A d i j e μ z))
  /-- Compare when the horizontal price basis is enlarged. -/
  includes {τ : Type} [Finite τ] (D : Dial S τ) (hD : D.Valid)
      (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (hf : d.Includes D f) (c : ℂ)
      {μ ν} (hμ : (A.alcove d).Trusted μ) (hν : (A.alcove D).Trusted ν)
      (h : (A.alcove d).FromBelow (A.alcove D) Eq f c μ ν) (z) :
    run A D i j e ν z = c * run A d i j e μ z

end WTProgram
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

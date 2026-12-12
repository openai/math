module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Basic
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport

/-!
# Algebraic Hermite transport

Variant of Main Lemma Horizontal interpolation, lines 2168–2184.

Starting from packet properties along a horizontal polynomial curve,
build a transport (with a return trip) between its values on an integer
grid and on the grid with an algebraic shift.

As for integral shifts in WJ, we change basis within each node of the
input grid (the packets are repeated there). We now also multiply the matrix
by a scalar to clear the new denominator from the shift. We retain linear-cost
height estimates in terms of house bounds for a fraction representation;
only the variable being shifted contributes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite

open Polynomial Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder HorizontalPacket

/-- Number of nodes in degree `D`. -/
def nodes (σ : ℝ) (D : ℕ) : ℕ := ⌈2 * D / σ ^ 2⌉₊

/-- Number of copies at each node. -/
def copies (σ : ℝ) (q : ℕ) : ℕ := ⌊σ * q⌋₊

/-- Transport with algebraic shift. -/
def InterpolationBound : Prop :=
  ∀ {d s : ℕ} [NeZero s] (S : Shape d s) {a σ : ℝ}, 2 ≤ d → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (d : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
      ∀ (K : Type) [Field K] [NumberField K]
        {R : Type} [CommRing R] [Algebra (𝓞 K) R]
        {D : ℕ} {g : G d (Polynomial R)},
        Horizontal S g D →
        ∀ (t : R) (H : ℝ), 0 ≤ H →
          (∃ x y : 𝓞 K, y ≠ 0 ∧
            algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x ∧
            ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) →
          let m := nodes σ D
          let ν := copies σ q
          Ride K P (fun j : Fin m × Fin ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
            (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
            (10 * m * ν * (Real.log (2 + m) + H))
            (10 * (d : ℝ)^3 * σ / a)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite

module

public import OAI.NumberTheory.ABC.Probes
public import OAI.NumberTheory.ABC.Certificate
public import OAI.NumberTheory.Vojta.Unbounded.FieldTerms

/-!
# Finite obstruction for lists over number fields

A form of Main `thm:fo` for use in the linear forms argument. Like
`ABC.finite_obstruction` from the WJ formalization this incorporates
explicit thresholds (e.g., Witt length at least 10⁶) and uses WJ's
special pattern `ABC.Scale` of degrees, radii, savings, list lengths,
separations, etc., rather than arbitrary input constants.

The crucial differences from WJ are the algebraic inputs and field cost.
Here they are integral as needed in the application; we bound their house
rather than height. Each list entry may use its own field and cost. There
is no cap on their degrees. For convenience we work with `B_u` directly
rather than the inf over generator boxes, and require a common field for
probing and reduction.

Also, as in WJ:

* `K` need not be totally imaginary.
* No unramified-reduction hypothesis is needed. Here reduction
  is axiomatized by a ring map into the Witt ring.
* Alternative row blocks need only be disjoint from the first; we do
  not assume full rank (the needed rank is a consequence).
* Arbitrarily large `T` suffice, given uniform polynomial growth.
-/

@[expose] public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open NumberField Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt

/-- Polynomial certificates as in Main `eq:fo-cert`. -/
def Certified (σ : Scale) (s : ℕ) [NeZero s] {Axis K : Type} [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (T : ℕ) (d : ProbeData K σ) {p : ℕ} [Fact p.Prime]
    (red : 𝓞 K →+* W p s (ZMod p)) : Prop :=
  ∀ target : Fin σ.N,
    HasCert
      (fun i x => red (z i x))
      (fun i l => (d.probe i l).map (W.base.comp red))
      d.first target
      (σ.Cstar * T * (p : ℝ) ^ (s - 1))
      (σ.rho * T * (p : ℝ) ^ (s - 1))

/-- Possibility of probes with polynomial certificates and a local saving. -/
def GivesProbes (σ : Scale) (s : ℕ) [NeZero s] {Axis K : Type} [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (H : Fin σ.N → ℝ) : Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : ProbeData K σ,
      (∀ i, d.h i = T * H i) ∧
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
          Certified σ s z T d red

/-- The incompatibility at fixed choices of parameters. -/
def NoList (σ : Scale) (s : ℕ) [NeZero s] (u : ℝ) (k : ℕ) (Axis : Type) : Prop :=
  ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (H : Fin σ.N → ℝ),
    (∀ i j, i < j → σ.separation * H i ≤ H j) →
    (∀ i, ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (f : 𝓞 L →+* 𝓞 K) (y : Axis → 𝓞 L),
      (∀ x, f (y x) = z i x) ∧
      (∀ x (v : InfinitePlace L), v (y x : L) ≤ Real.exp (2 * H i / k)) ∧
      C * cost u L ≤ H i) →
    ¬ GivesProbes σ s z H

/-- The finite obstruction. We can fix the local saving rate and degree and
radius factors through `S` before the high digit parameter `k`, which we can
itself fix before the number of channels and the list length. -/
def ListObstruction : Prop :=
  ∀ (s : ℕ) [NeZero s], 10 ^ 6 ≤ s →
    ∀ u : ℝ, 0 < u →
      ∀ᶠ S : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
        ∀ (Axis : Type) [Fintype Axis] [DecidableEq Axis] [Nonempty Axis] (n₀ : ℕ),
          ∃ σ : Scale, σ.S = S ∧ n₀ ≤ σ.n ∧ NoList σ s u k Axis

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

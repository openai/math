module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Output
public import OAI.NumberTheory.Transcendence.Modularity.CNL.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.KrullDimension.Basic

/-! # Growth on the auxiliary deformation space

An intermediate statement in the modularity argument.
Given a panel with a seed occurrence, generates a base family of points.
Given auxiliary primes with sufficiently large gaps on enough of the base
family, generates a larger family allowing diamond ramification there.
Given a fixed domain surjecting onto the corresponding framed tester
rings for many such choices, the points are sufficiently numerous
to avoid accidental low-order vanishing, and even to interpolate other
points. Quantitative in a weight parameter.

Here we require only the last conclusion in forms suitable for the two
needs: interpolation and nonvanishing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

namespace Volume

open Filter
open Nat (Primes)
open Arith Arith.Local IsLocalRing

variable {p : Primes}

/-- Single packet, with its attached representation; unperturbed panel
tests off-Q, diamond tests at Q. -/
structure Sample (ρ : Res p) (P : Panel) (x : ℕ) (Q : Finset Primes)
    (e : Entry) (r : GR GQ (OBar p)) : Prop where
  residual : e.Residual ρ
  attach : e.Attached ρ r
  m_le : e.m ≤ x^10000
  i_le : e.i ≤ x^10000
  hits (q) : q ∉ Q → (P q).Hits p e
  dia (q) : q ∈ Q → ∃ (a b : GLq.XT q) (n : ℕ),
    a ^ (p.val ^ n) = 1 ∧ b ^ (p.val ^ n) = 1 ∧ (Probe.dia a b).Hits p e
  sign (q) : q ∈ Q → (r.loc q).det (art q (-1)) = 1

/-- The tester points admit interpolation, and don't lose the chosen
nonvanishing in `R`. Each conclusion is conditional on having a surjection
onto the relevant framed tester ring. -/
structure Wide {O : Type} [CommRing O] [IsLocalRing O] [Algebra O (OBar p)]
    (b : ℕ) {R : CNL O} (z : R) (x : ℕ) {I : Type} [Fintype I]
    (r : I → GR GQ (OBar p)) : Prop where
  interp (r₀ : GR GQ O) :
    let s := Option.elim' (r₀.map (algebraMap O (OBar p))) r
    ∀ f : R →ₐ[O] MvPowerSeries (Fin b) (tester O s), Function.Surjective f →
    ∃ c : I → Qpbar p, ∀ t : tester (OBar p) s,
      ‖(tester.eval _ s none t : Qpbar p) -
        ∑ i : I, c i * tester.eval _ s (some i) t‖ * (p.val : ℝ)^(x^9996) ≤ 1
  nonvanish (f : R →ₐ[O] MvPowerSeries (Fin b) (tester O r)) :
    Function.Surjective f →
    z ∉ (maximalIdeal O).map (algebraMap O R) →
    ∀ t : tester O r, f z = MvPowerSeries.C t →
      tester.extend O r (OBar p) t ∉
        (maximalIdeal (OBar p)).map (algebraMap (OBar p) (tester (OBar p) r))

/-- Growth statement. `b` frame directions, `m` auxiliary primes.
The coefficient field here handles integrality of Pat traces,
not requiring individual packet eigenvalues to lie in this particular
base. -/
class GrowthTheory : Prop where
  growth {p : Primes} {ρ : Res p} (hρ : ρ.Good)
    {P : Panel} (hP : P.Good p) (ho : P.Occurs ρ) :
    ∀ᶠ (F : CoeffField p) in largeCoeff p,
    ∀ (b m C : ℕ) (R : CNL (integers F)),
    IsDomain R → Function.Injective (algebraMap (integers F) R) →
    ringKrullDim R ≤ 4 + 2*m + b →
    ∀ z : R,
    ∀ᶠ x : ℕ in atTop, ∃ (d : ℕ)
      (I : Type) (_ : Fintype I) (e : I → Entry) (r : I → GR GQ (OBar p)),
      Nonempty I ∧ (∀ i, Sample ρ P x ∅ (e i) (r i)) ∧
      ∀ Q : Finset Primes, Q.card = m → P.Fresh p Q →
      (∀ q ∈ Q, q.val ≡ 1 [MOD p.val^d]) →
      ∀ S : Finset I, Fintype.card I ≤ C * S.card →
      (∀ i ∈ S, ∀ q ∈ Q, 1 ≤ ‖(r i).gap q‖ * (p.val : ℝ)^C) →
      ∃ (J : Type) (_ : Fintype J) (e' : J → Entry) (r' : J → GR GQ (OBar p)),
      Nonempty J ∧ (∀ j, Sample ρ P x Q (e' j) (r' j)) ∧ Wide b z x r'

end Volume
end OAI.NumberTheory.Transcendence.Modularity

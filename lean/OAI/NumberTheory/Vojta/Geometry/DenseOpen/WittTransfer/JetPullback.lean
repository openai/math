module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TransferCriterion
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.FrobeniusExtraction
public import OAI.NumberTheory.ABC.Witt.Defs

/-!
## Pullback and symbol (interface)

Given a list of charts of a source field, we ask for Witt lifts and a
symbol extraction property. These are meant to have freely prescribed
jets of the log coordinates, though we don't need the prescription in
the interface. All the special-characteristic assertions use the
given reduction (`ExtensionDatum`); no whole variety in positive
characteristic is needed.

See [L] §2 (lemma "Witt filtration"), §5 (yielding equation
"spread-symbol"). Here instead of bundles, log bases are specified,
and twisting is encoded by explicit bounds on coefficients. Regularity
statements meant to hold on spreading out become complexity bounds in
terms of fixed chart generators, compatible with `GoodExtraction`.

Our lift, on each chart, takes the field and produces a sequence
of Witt vectors, using polynomial coefficients in velocity variables
(Y, one copy of the chart indices for each positive Witt slot).
"Witness" allows extraction of tensors from a polynomial in lifts of
field elements, provided this evaluation has the desired nonvanishing
and bounds. The charts to be used, the functions to be substituted
in this polynomial, and the twist factors can all depend on the source.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets

open Filter MvPolynomial OAI.NumberTheory.ABC.Witt
open KaehlerDifferential Module

variable {k : Type} [Field k] {U : UltraDatum k}
variable {G : Type} [Field G] [Algebra k G]

abbrev Slots (s : ℕ) := {j : Fin s // 0 < j.val}
abbrev Vel (E : ExtensionDatum U G) (J : Type) (s : ℕ) (i : U.I) :=
  MvPolynomial (Slots s × J) (E.G' i)

variable {J B : Type} {s : ℕ} {E : ExtensionDatum U G}

/-- Velocity energy. -/
def Ewt (p : ℕ) (t : Slots s × J) : ℝ :=
  (t.1.val.val : ℝ) * (p : ℝ) ^ t.1.val.val

lemma strictMono_energy (p : ℕ) [Fact p.Prime] :
    StrictMono (fun n : ℕ => (n : ℝ) * (p : ℝ)^n) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  exact fun _ _ h => mul_lt_mul (by exact_mod_cast h) (pow_le_pow_right₀ hp.le h.le)
    (pow_pos (zero_lt_one.trans hp) _) (by positivity)

/-- All velocity coefficients of Witt slot j have complexity O(p^j). -/
def Good (A : Subalgebra k G)
    (w : ∀ i, W (U.p i) s (Vel E J s i)) : Prop :=
  ∀ j : Fin s, E.CostAll A (fun i => U.p i ^ j.val)
    (fun i => Set.range (fun d => AddMonoidAlgebra.coeff ((w i).slot j) d))

variable [NeZero s]

/-- Witt lifts on a list of charts, compatible with a fixed lift of constants.
We request two complexity bounds used for the translated witness. -/
structure Lifts (E : ExtensionDatum U G) [Fintype J] (chart : B → Chart k G J)
    (const : k →+* Ultrafield U.u (fun i => W (U.p i) s (U.k' i))) where
  lift : B → G →+* Ultrafield U.u (fun i => W (U.p i) s (Vel E J s i))
  base (b : B) (g : G) :
    ∀ᶠ i in U.u, W.base ((lift b g).rep i) = C (E.red i g)
  comm (b : B) (a : k) :
    ∀ᶠ i in U.u, (lift b (algebraMap k G a)).rep i =
      W.map (algebraMap (U.k' i) _) ((const a).rep i)
  good (b : B) (g : G) (hg : g ∈ (chart b).R) : Good (chart b).R (lift b g).rep

  log (b : B) (g : G) (hg : ∃ u : G, u ≠ 0 ∧ u ∈ (chart b).R ∧ u⁻¹ ∈ (chart b).R ∧
      ∃ e : J → ℕ, g = u * ∏ j, (chart b).x j ^ e j) :
    Good (chart b).R fun i => W.teich (C ((E.red i g)⁻¹)) * (lift b g).rep i

variable [Fintype J] {chart : B → Chart k G J}
variable {const : k →+* Ultrafield U.u (fun i => W (U.p i) s (U.k' i))}

/-- Symbol extraction property of lifts. -/
def Witness (H : Lifts E chart const) : Prop :=
  ∀ (I : Type) [Fintype I] (t : I → G) (pilot : ∀ i, WP I s (U.k' i))
    (N q : ℕ) (_ : q > 0) (h : B → G),
    let P := fun i => U.p i ^ (s-1)
    let Q : B → ∀ i, Vel E J s i :=
      fun b i => waeval (fun a => (H.lift b (t a)).rep i) (pilot i)
    (∀ᶠ i in U.u, Deg (energy (U.p i)) ((N * P i : ℕ) : ℝ) (pilot i)) →
    (∃ b, ∀ᶠ i in U.u, Q b i ≠ 0) →
    (∀ b, E.CostAll (chart b).R P (fun i => Set.range (fun d =>
       E.red i (h b) ^ (q * P i) * AddMonoidAlgebra.coeff (Q b i) d))) →

    ∀ e : Basis J G Ω[G⁄k],
      ∃ loss : Finset G, ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ R : MvPolynomial (Slots s × J) G,
        R ≠ 0 ∧ R.totalDegree ≤ N * T ∧
        ∀ b d, h b ^ T * AddMonoidAlgebra.coeff (inBasis e (chart b).b R) d ∈
          Submodule.span (chart b).R (loss : Set G)

def IsLift (const : k →+* Ultrafield U.u (fun i => W (U.p i) s (U.k' i))) : Prop :=
  ∀ a, Ultrafield.map (fun _ => W.base) (const a) = U.incl a

/-- Witt jets on source charts, with scalar lifting. -/
structure Claim : Prop where
  scalar {k : Type} [Field k] [CharZero k] (U : UltraDatum k) (s : ℕ) [NeZero s] :
    ∃ const : k →+* Ultrafield U.u (fun i => W (U.p i) s (U.k' i)), IsLift const
  jets {k : Type} [Field k] {U : UltraDatum k}
    {G J B : Type} [Field G] [Algebra k G] [Fintype J] [Fintype B]
    {s : ℕ} [NeZero s]
    {const : k →+* Ultrafield U.u (fun i => W (U.p i) s (U.k' i))}
    {E : ExtensionDatum U G} :
    IsLift const → E.GoodExtraction →
    ∀ chart : B → Chart k G J, ∃ H : Lifts E chart const, Witness H

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets

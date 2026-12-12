module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Variation
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.ProductInequality
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Descent

/-!
# The two main theorems: adelic inequality and descent of relations

`SubspaceAndDescent` below: the joint statement.
See also the Atlas (ATwo): correspondence, verification, conventions.

This presentation focuses on **just** the statements of
the two theorems, apart from, e.g., other definitions useful in
the proof, or for further constructions in the corollary and
later in the paper.

Recall:

* Number fields in `Type`. Algebraic closure of ℚ inside ℂ: `qbar`.
  At p, choose any embedding into Mathlib's `PadicAlgCl p`.
* `GaussManin.Family qbar d`: smooth affine family of pure relative
  dimension d over a nonempty open of the affine line over qbar.
  We present the bases as principal opens.
* We will get a variation on the whole assigned open, with
  algebraic de Rham frames and comparison. Use such bases
  (everything assigned) around an allowed endpoint.
* `Frame`: de Rham frame; `Reading`: period matrices
  in this frame — Betti to de Rham (column vectors), using
  some rational Betti bases. All for the normalized cohomology
  H^d(d).
* Horizontal generator: in such frames and at endpoint 1.
  Use `IsGen` (explicit series, p-adic evaluation,
  condition of rationality at Betti).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

namespace Joint

open GaussManin AlgebraicGeometry Matrix

/-! ### Assignments -/

/-- Sets of allowed endpoints. -/
abbrev Allowed :=
  ∀ {d}, Family qbar d → Set qbar

/-- All endpoints on this base are allowed. -/
def Full (A : Allowed) {d} (F : Family qbar d) : Prop :=
  ∀ t, F.Here t → t ∈ A F

/-- Framed variation: Gauss–Manin, transversality,
disk Betti cohomology and comparison. -/
structure Varies {d} (F : Family qbar d) (op : AddMonoid.End F.DR) : Prop where
  katz : ∃ w, F.Katz w op
  framed : F.Framed
  filtration : F.HasFiltration op
  comparison {n : Type} [DecidableEq n] [Fintype n]
    (e : F.Frame n) (P : Pack n) (reading : F.Reading e P) :
    ∃ L, F.Equation op e L ∧ L.Accepts P ∧
      ∀ σ z, F.D.eval₂ σ z ≠ 0 →
        ∃ r : ℝ, 0 < r ∧
          ∀ z' r', 0 < r' → Metric.ball z' r' ⊆ Metric.ball z r →
            Nonempty (F.Probe σ (Metric.ball z' r')) ∧
            ∀ p : F.Probe σ (Metric.ball z' r'), p.Stable ∧ p.Charts e P L

/-- Conditions on an assignment. -/
structure Sound (A : Allowed) : Prop where
  here {d} (F : Family qbar d) (t : qbar) :
    t ∈ A F → F.Here t
  /-- A nonempty Zariski open; in fact we can restrict to just
  that open. -/
  opens {d} (F : Family qbar d) :
    (A F).Nonempty ∧ ∃ G : Family qbar d, G.Restricts F ∧ Full A G ∧
      ∀ t, t ∈ A F ↔ G.Here t
  constant {d} (F : Family qbar d) : F.Constant → Full A F
  /-- Compatibility with affine parameter changes,
  conjugation and open restriction. -/
  transport {d} (F G : Family qbar d)
    (τ : qbar →+* qbar) (t t' a : qbar) (r : F.R →+* G.R)
    (c : SFT.Cart (Sp.map r) G.space F.space) :
    (∀ x, r (algebraMap qbar _ x) = algebraMap qbar _ (τ x)) →
    r F.u = algebraMap qbar _ (τ t) + algebraMap qbar _ a * (G.u - algebraMap qbar _ t') →
    a ≠ 0 → G.Here t' → (t ∈ A F ↔ t' ∈ A G)

  varies (d) :
    ∃ op : ∀ F : Family qbar d, AddMonoid.End F.DR,
      (∀ F : Family qbar d, Full A F → Varies F (op F)) ∧
      -- Also: algebraic Gauss–Manin on any base, compatible with restriction
      (∀ F : Family qbar d, ∃ w, F.Katz w (op F)) ∧
      ∀ (F G : Family qbar d) (r : F.R →+* G.R) (c : SFT.Cart (Sp.map r) G.space F.space),
        r.comp (algebraMap qbar _) = algebraMap qbar _ →
        r F.u = G.u →
        ∀ x, op G (F.spN c x) = F.spN c (op F x)

/-! ### Horizontal generators at a prime -/

/-- Comparison matrices of the objects, with common parameter
and allowed endpoint 1. -/
inductive Comparisons (A : Allowed) : PackPred where
| family {n : Type} [DecidableEq n] [Fintype n] {d}
    (F : Family qbar d) (e : F.Frame n) (P : Pack n) :
    Full A F → F.Here 1 → F.Reading e P → Comparisons A P
| sum {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : Pack n} {Q : Pack m} :
    Comparisons A P → Comparisons A Q → Comparisons A (P.sum Q)
| tensor {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : Pack n} {Q : Pack m} :
    Comparisons A P → Comparisons A Q → Comparisons A (P.kronecker Q)
| dual {n : Type} [DecidableEq n] [Fintype n] {P : Pack n} :
    Comparisons A P → Comparisons A P.dual
| zero : Comparisons A (1 : Pack Empty)
| unit : Comparisons A (1 : Pack Unit)

variable {p : ℕ} [Fact p.Prime]

/-- Horizontal generator, with its endpoint comparison matrix.
Allow also change of endpoint bases. -/
inductive Generator (A : Allowed) (i : qbar →+* PadicAlgCl p) :
    ∀ {n : Type} [DecidableEq n] [Fintype n],
      GL n ℂ → (n → PadicAlgCl p) → Prop where
| value {n : Type} [DecidableEq n] [Fintype n] (P : Pack n) (x) :
    Comparisons A P → IsGen i P x →
    Generator A i (P (algebraMap qbar ℂ) 1) x
| change {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : GL n ℂ} {Q : GL m ℂ} (B : Matrix m n ℚ) (D : Matrix m n qbar) {x} :
    Function.Bijective B.mulVec → Function.Bijective D.mulVec →
    D.map (algebraMap qbar ℂ) * P.val = Q.val * B.map (algebraMap ℚ ℂ) →
    Generator A i P x → Generator A i Q (D.map i *ᵥ x)

/-- Finite tuple of horizontal generators. -/
inductive GeneratorTuple (A : Allowed) (i : qbar →+* PadicAlgCl p) :
    ∀ {n : Type} [DecidableEq n] [Fintype n],
      GL n ℂ → (n → PadicAlgCl p) → Prop where
| single {n : Type} [DecidableEq n] [Fintype n] {P : GL n ℂ} {x} :
    Generator A i P x → GeneratorTuple A i P x
| empty : GeneratorTuple A i (1 : GL Empty ℂ) 0
| pair {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P : GL n ℂ} {Q : GL m ℂ} {x y} :
    GeneratorTuple A i P x → GeneratorTuple A i Q y →
    GeneratorTuple A i (Groups.glSum (P, Q)) (Sum.elim x y)

/-- Field of horizontal periods. -/
def horizontalField (A : Allowed) (i : qbar →+* PadicAlgCl p) :=
  IntermediateField.adjoin ℚ (Set.range i ∪
    {y | ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (P : GL n ℂ) (x : n → PadicAlgCl p),
      Generator A i P x ∧ ∃ j, x j = y})

attribute [local instance] Arith.primes_fact

abbrev Embeddings := ∀ p : Nat.Primes, qbar →+* PadicAlgCl p

/-- KZ field at infinity, horizontal fields at primes. -/
def fields (A : Allowed) (i : Embeddings) : Fields
  | none => KZ.periodField.restrictScalars ℚ
  | some p => horizontalField A (i p)

/-! ### Conclusions, with a common assignment -/

open CurvePeriods Arith

structure Both (A : Allowed) : Prop where

  /-- thm:adelic. S runs over finite sets of places containing the infinite ones.
  At each v choose an embedding inducing v and a basis of linear forms. -/
  subspace (i : Embeddings)
    (F : Type) [Field F] [NumberField F] (S : Marks F)
    (r : ℕ) (hr : 2 ≤ r)
    (σ : ∀ v : S, F →+* closureAt v.val.base)
    (hσ : ∀ v x, ‖σ v x‖ = v.val.abv x)
    (L : ∀ v : S, Matrix (Fin r) (Fin r) (closureAt v.val.base))
    (hL : ∀ v : S, LinearIndependent (closureAt v.val.base) (L v).row)
    (coeffs : ∀ v j k, L v j k ∈ fields A i v.val.base)
    (ε : ℝ) (hε : 0 < ε) :

    ∃ U : Finset (Submodule F (Fin r → F)), (∀ W ∈ U, W ≠ ⊤) ∧
    ∀ x : Fin r → F, x ≠ 0 →
      ∏ v : S, ∏ j : Fin r,
        (‖(L v *ᵥ (σ v ∘ x)) j‖ / supNormAt v.val x) ^ v.val.weight
        ≤ (∏ᶠ v : Place F, supNormAt v x ^ v.weight) ^ (-(r : ℝ) - ε) →
      ∃ W ∈ U, x ∈ W

  /-- thm:locus. The qbar-locus of a tuple of generators,
  pulled back to Betti via comparison, is defined over ℚ. -/
  descent (p : ℕ) [Fact p.Prime] (i : qbar →+* PadicAlgCl p)
    (n : Type) [DecidableEq n] [Fintype n]
    (P : GL n ℂ) (b : n → PadicAlgCl p) (hb : GeneratorTuple A i P b) :

    ∃ S : Set (MvPolynomial n ℚ),
      P.val.mulVec ⁻¹' loc i b = zeros (algebraMap ℚ ℂ) S

end Joint

open Joint

/-- Adelic Subspace Theorem and descent of relations. -/
def SubspaceAndDescent : Prop :=
  ∃ A : Allowed, Sound A ∧ Both A

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

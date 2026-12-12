module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Family
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Series

/-!
# Corroboration: horizontal sections

In the geometric application:

* the basic objects will have a connection (Katz) and actual local Betti
  frames providing charts as below;
* then we can take sums, products and duals;
* in this generality we explain why the `IsGen` formulation works for
  horizontal sections, including testing in an arbitrary rational frame.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open Polynomial Matrix Filter Groups
open scoped Topology Kronecker

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Connection matrix (`N/d`, with plus sign) in an algebraic frame. -/
structure Law (n : Type) where
  d : qbar[X]
  N : Matrix n n qbar[X]

namespace Law

variable (L : Law n)

def sum (L : Law n) (M : Law m) : Law (n ⊕ m) where
  d := L.d * M.d
  N := fromBlocks (M.d • L.N) 0 0 (L.d • M.N)

def tensor (L : Law n) (M : Law m) : Law (n × m) where
  d := L.d * M.d
  N := M.d • (L.N ⊗ₖ (1 : Matrix m m _)) + L.d • ((1 : Matrix n n _) ⊗ₖ M.N)

def dual (L : Law n) : Law n where
  d := L.d
  N := - L.Nᵀ

/-- Domain of definition. -/
def ordinary (σ : qbar →+* ℂ) (z : ℂ) : Prop := L.d.eval₂ σ z ≠ 0

/-- Local Betti basis test. A chart at z is an analytic solution
giving the comparison matrices up to right rational change of basis. -/
structure Chart (P : Pack n) (σ : qbar →+* ℂ) (z : ℂ)
    (f : ℂ → GL n ℂ) : Prop where
  ordinary : L.ordinary σ z
  analytic (j k : n) : AnalyticAt ℂ (fun w => (f w).val j k) z
  solves : ∀ᶠ w in 𝓝 z, ∀ j k : n,
    L.d.eval₂ σ w * deriv (fun t => (f t).val j k) w +
      ∑ l, (L.N j l).eval₂ σ w * (f w).val l k = 0
  comparison : ∀ᶠ w in 𝓝 z, SameBetti (P σ w) (f w)

/-- Our criterion for a connection equipped with Betti local system
on an open of the line. Property of the connection matrix
and a choice of period matrix at each point. -/
def Accepts (P : Pack n) : Prop :=
  L.d ≠ 0 ∧ ∀ σ z, L.ordinary σ z → ∃ f, L.Chart P σ z f

/-- Formal horizontality after presenting fractions with common denominator. -/
def Horizontal (d : PowerSeries qbar) (a : n → PowerSeries qbar) : Prop :=
  ∀ j, L.d * (PowerSeries.derivative (a j) * d - a j * PowerSeries.derivative d)
    + ∑ k, (L.N j k : PowerSeries qbar) * a k * d = 0

/-- In chart coordinates the germ is a locally constant rational vector. -/
def Betti (P : Pack n) (g : (qbar →+* ℂ) → ℂ → n → ℂ) : Prop :=
  ∀ σ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.ordinary σ z ∧
    ∀ f, L.Chart P σ z f → ∃ b : n → ℚ, ∀ᶠ w in 𝓝 z,
      g σ w = (f w).val *ᵥ fun j => (b j : ℂ)

/-- Generator via horizontal section. -/
def Direct {p : ℕ} [Fact p.Prime] (i : qbar →+* PadicAlgCl p)
    (P : Pack n) (x : n → PadicAlgCl p) : Prop :=
  ∃ (d : PowerSeries qbar) (a : n → PowerSeries qbar),
    Strict i d ∧ (∀ j, Strict i (a j)) ∧ sval i d 1 ≠ 0 ∧
    (∀ j, x j = sval i (a j) 1 / sval i d 1) ∧
    L.Horizontal d a ∧
    L.Betti P (fun σ z j => sval σ (a j) z / sval σ d z)

end Law

/-- Evaluator of rational functions near any allowed endpoint (and
on complex domains, in particular on a punctured neighborhood). -/
def Eval {k F : Type} [Field k] [Field F] (D : k[X]) (σ : k →+* F)
    (z : F) (r : Loc D →+* F) : Prop :=
  r.comp (algebraMap k _) = σ ∧ r (coord D) = z

/-- Tuple of strict fractions, recording complex germs and p-adic value
in given coordinates. -/
def Fractions {n : Type} {p : ℕ} [Fact p.Prime]
    (i : qbar →+* PadicAlgCl p) (x : n → PadicAlgCl p)
    (g : (qbar →+* ℂ) → ℂ → n → ℂ) : Prop :=
  ∀ j, FracVal i (x j) (fun σ z => g σ z j)

/-- Passing to another frame valid at 1. A is matrix taking original
coordinate vectors to new coordinates. Includes existence and
coordinate invariance of fractions over strict series.

We work with section germs recorded through their analytic germs
at all complex embeddings. Matching on such germs with the
series presented is precise (`FracVal`).
-/
def FrameChanges : Prop :=
  ∀ {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {p : ℕ} [Fact p.Prime] (i : qbar →+* PadicAlgCl p)
    (D : qbar[X]) (_ : D.eval 1 ≠ 0) (A : Matrix m n (Loc D))
    (B : Matrix n m (Loc D)) (_ : B * A = 1),
  ∃ (v : Loc D →+* PadicAlgCl p) (_ : Eval D i 1 v)
    (C : (qbar →+* ℂ) → ℂ → Matrix m n ℂ),
    (∀ σ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ r, Eval D σ z r ∧ C σ z = A.map r) ∧
    ∀ x g, Fractions i x g ↔
      Fractions i (A.map v *ᵥ x) (fun σ z => C σ z *ᵥ g σ z)

/-- Identity of fractions: can test on any complex germ. -/
def Identity : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (i : qbar →+* PadicAlgCl p)
    (a b d e : PowerSeries qbar)
    (_ : Strict i a) (_ : Strict i b) (_ : Strict i d) (_ : Strict i e)
    (_ : d ≠ 0) (_ : e ≠ 0) (σ : qbar →+* ℂ),
    a * e = b * d ↔ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      sval σ a z / sval σ d z = sval σ b z / sval σ e z

structure Law.Correct (L : Law n) (P : Pack n) : Prop where
  chart {σ z f} : L.Chart P σ z f → ∀ᶠ w in 𝓝 z, L.Chart P σ w f
  compatible {σ z f g} : L.Chart P σ z f → L.Chart P σ z g →
    ∃ W : GL n ℚ, ∀ᶠ w in 𝓝 z,
      g w = f w * GeneralLinearGroup.map (algebraMap ℚ ℂ) W
  punctured (σ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.ordinary σ z
  betti {p : ℕ} [Fact p.Prime] (i : qbar →+* PadicAlgCl p) (x) (g) :
    Fractions i x g → (BettiGerm P g ↔ L.Betti P g)
  horizontal {p : ℕ} [Fact p.Prime] (i : qbar →+* PadicAlgCl p)
      (d : PowerSeries qbar) (a : n → PowerSeries qbar) :
    Strict i d → (∀ j, Strict i (a j)) → sval i d 1 ≠ 0 →
    L.Betti P (fun σ z j => sval σ (a j) z / sval σ d z) →
    L.Horizontal d a
  iff {p : ℕ} [Fact p.Prime] (i : qbar →+* PadicAlgCl p) (x : n → PadicAlgCl p) :
    IsGen i P x ↔ L.Direct i P x
  dual : L.dual.Accepts P.dual
  dual_chart {σ z f} : L.Chart P σ z f →
    L.dual.Chart P.dual σ z (fun w => glDual (f w))
  combine {m : Type} [DecidableEq m] [Fintype m] (M : Law m) (Q : Pack m) :
    M.Accepts Q →
    (L.sum M).Accepts (P.sum Q) ∧
    (L.tensor M).Accepts (P.kronecker Q) ∧
    ∀ σ z f g, L.Chart P σ z f → M.Chart Q σ z g →
      (L.sum M).Chart (P.sum Q) σ z (fun w => glSum (f w, g w)) ∧
      (L.tensor M).Chart (P.kronecker Q) σ z (fun w => glTens (f w, g w))

structure Horizontality : Prop where
  law {n : Type} [DecidableEq n] [Fintype n] (L : Law n) (P : Pack n) :
    L.Accepts P → L.Correct P
  frames : FrameChanges
  identity : Identity
  denominators {K : Type} [Field K] (a : PowerSeries K) :
    DenomGrowth a ↔
    ∃ D : ℕ → ℕ,
      (∀ l, 0 < D l ∧ ∀ i ≤ l, IsIntegral ℤ ((D l : K) * PowerSeries.coeff i a)) ∧
      (fun l => Real.log (D l) / Real.log 2) =O[atTop] (fun l => (l : ℝ) + 1)

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

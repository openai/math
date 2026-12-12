module

public import OAI.NumberTheory.Transcendence.SemialgebraicVolume.Decidability
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Effective convex normal form

An output specifies dimensions and quantifier-free ordered-field formulas
describing an open domain, the graph of a height function on that domain
and the family of bodies. Each formula is parameter-free.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.SemialgebraicVolume
namespace ConvexTest

open MeasureTheory Topology

abbrev Vec (n : ℕ) := Fin n → ℝ

variable {p k d : ℕ}

/-- Open witness box `(0,1)^k`. -/
def witnesses (k : ℕ) : Set (Vec k) :=
  {u | ∀ i, u i ∈ Set.Ioo 0 1}

/-- `K_{a,u}` of the theorem. -/
def body (h : Vec p × Vec k × Vec d → ℝ)
    (a : Vec p) (u : Vec k) : Set (Vec d × ℝ) :=
  {x | x.1 ∈ Set.Icc 0 1 ∧ x.2 ∈ Set.Icc 0 1 ∧ x.2 ≤ h (a,u,x.1)}

/-- Height and Hessian bounds on a slice.
The matrix inequality is written in quadratic-form form,
with the Hessian given by the second Fréchet derivative. -/
def bounds (f : Vec d → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 1, 1/4 < f t ∧ f t < 3/4 ∧
    ∀ v, fderiv ℝ (fderiv ℝ f) t v v ≤ -(∑ i, v i ^ 2) / d

/-- Derivatives appearing in `bounds` are genuine; Hessian symmetric. -/
def Regular (f : Vec d → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 1,
    let H := fderiv ℝ (fderiv ℝ f) t
    (∀ᶠ x in 𝓝 t, HasFDerivAt f (fderiv ℝ f x) x) ∧
    HasFDerivAt (fderiv ℝ f) H t ∧
    ∀ v w, H v w = H w v

/-- Conditions on a height function. As usual, it is defined also
off `D`; those values are not part of the result. -/
def GoodHeight (φ : Fml VLang p)
    (D : Set (Vec p × Vec k × Vec d)) (h : Vec p × Vec k × Vec d → ℝ) : Prop :=
  IsOpen D ∧ AnalyticOnNhd ℝ h D ∧
  Set.univ ×ˢ (witnesses k ×ˢ Set.Icc 0 1) ⊆ D ∧
  (∀ a u, u ∈ witnesses k →
    Regular (fun t => h (a,u,t)) ∧
    bounds (fun t => h (a,u,t)) ∧
    IsCompact (body h a u) ∧ Convex ℝ (body h a u) ∧
    (interior (body h a u)).Nonempty ∧
    volume (body h a u) ≤ 1/2) ∧
  ∀ a, φ.veval a ↔ ∃ u ∈ witnesses k, volume (body h a u) = 1/2

/-- A successful output, with coordinate order `a, u, t[, s]`.
In the family the witness-box condition is included. -/
def Correct (φ : Fml VLang p) (out : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ (k d : ℕ) (D : Set (Vec p × Vec k × Vec d))
    (h : Vec p × Vec k × Vec d → ℝ)
    (dom : Fml FLang (p+k+d))
    (graph family : Fml FLang (p+k+(d+1))),
    out = (k, d, dom.fencode, graph.fencode, family.fencode) ∧
    1 ≤ k ∧ 1 ≤ d ∧
    GoodHeight φ D h ∧
    dom.QF ∧ graph.QF ∧ family.QF ∧
    ∀ (a : Vec p) (u : Vec k) (t : Vec d) (s : ℝ),
      (dom.feval (Fin.append (Fin.append a u) t) ↔ (a,u,t) ∈ D) ∧
      (graph.feval (Fin.append (Fin.append a u) (Fin.snoc t s)) ↔
        (a,u,t) ∈ D ∧ s = h (a,u,t)) ∧
      (family.feval (Fin.append (Fin.append a u) (Fin.snoc t s)) ↔
        u ∈ witnesses k ∧ (t,s) ∈ body h a u)

end ConvexTest

/-- Effective convex normal form. Input: arity and formula code.
No specification of the output on invalid inputs.
This applies to every formula, in particular also to its negation
(`Fml.not`). -/
def EffectiveNormalForm : Prop :=
  ∃ reduceFormula : ℕ × ℕ → ℕ × ℕ × ℕ × ℕ × ℕ,
    Computable reduceFormula ∧
      ∀ p (φ : Fml VLang p), ConvexTest.Correct φ (reduceFormula (p, φ.vencode))

end OAI.NumberTheory.Transcendence.SemialgebraicVolume

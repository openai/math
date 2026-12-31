module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.PagesDefs
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian panels

Along an exact length-preserving functor J, realize a book of Gaussian
pages on **every object** J(X), with the flag cuts natural on the
source category. Joint cuts on each page have compatible complements,
conveniently expressed with commuting projectors. Letters can be permuted
by "gates". This encodes a version of P7's Gaussian page interface
(r1-2 diagram, r12 flags, Weighted 6).

Here we specify only marginal Gaussian laws and pair second moment, rather
than the joint Gaussian law itself.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open MeasureTheory ProbabilityTheory

/-- Algebraic panel. `gate e` precomposes by e, a right action. -/
structure PanelOps (Ω : Type) (C D : Ac) where
  J : AF C D
  proj : {ι : Type} → [Fintype ι] → Page Ω ι → (ι → ℝ) → ℝ → AT J J
  gate : Equiv.Perm Ω → AI J J

variable {Ω : Type} {C D : Ac}

/-- Equations on panels, not requiring lengths. -/
structure PanelOps.Laws (P : PanelOps Ω C D) : Prop where
  idem {ι : Type} [Fintype ι] (p : Page Ω ι) (x : ι → ℝ) (t : ℝ) (X : C) :
    (P.proj p x t).app X ≫ₐ (P.proj p x t).app X = (P.proj p x t).app X
  lower {ι κ : Type} [Fintype ι] [Fintype κ]
      (p : Page Ω ι) (q : Page Ω κ) {x y} (h : p.point x = q.point y)
      {s t : ℝ} (hst : s ≤ t) (X : C) :
    (P.proj p x t).app X ≫ₐ (P.proj q y s).app X = (P.proj p x t).app X
  comm {ι : Type} [Fintype ι] (p : Page Ω ι) (x y : ι → ℝ) (s t : ℝ) (X : C) :
    (P.proj p x s).app X ≫ₐ (P.proj p y t).app X =
      (P.proj p y t).app X ≫ₐ (P.proj p x s).app X
  gate_one (X : C) : ((P.gate 1).app X).hom = aid _
  gate_mul (e e' : Equiv.Perm Ω) (X : C) :
    ((P.gate (e * e')).app X).hom = ((P.gate e).app X).hom ≫ₐ ((P.gate e').app X).hom
  gate_proj {ι : Type} [Fintype ι] (p : Page Ω ι) (x : ι → ℝ)
      (t : ℝ) (e : Equiv.Perm Ω) (X : C) :
    (P.proj p x t).app X ≫ₐ ((P.gate e).app X).hom =
      ((P.gate e).app X).hom ≫ₐ (P.proj (p.comap e) x t).app X

/-- Predicted one-dimensional Gaussian. -/
def Page.gauss {ι : Type} [Fintype ι] (p : Page Ω ι) (rate : ℝ) (x : ι → ℝ) : Measure ℝ :=
  gaussianReal 0 (rate * p.dot x x).toNNReal

/-- Full panel including length laws, at variance rate `rate`. -/
structure Panel (Ω : Type) (C D : Ac) [Abel C] [Measured C] [Abel D] [Measured D]
    extends PanelOps Ω C D where
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  laws : toPanelOps.Laws
  exactJ : J.Exact
  len_J (X : C) : len D (J X) = len C X
  rank_proj {ι : Type} [Fintype ι] (p : Page Ω ι) (x : ι → ℝ) (t : ℝ) (X : C) :
    (len D).rk ((proj p x t).app X) =
      len C X * (p.gauss rate x).real (Set.Ici t)
  rank_pair {ι : Type} [Fintype ι] (p : Page Ω ι) (x y : ι → ℝ) :
    ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
      (∫ z, z.1 * z.2 ∂μ) = rate * p.dot x y ∧
      ∀ (s t : ℝ) (X : C),
        (len D).rk ((proj p x s).app X ≫ₐ (proj p y t).app X) =
          len C X * μ.real (Set.Ici s ×ˢ Set.Ici t)

variable [Abel C] [Measured C] [Abel D] [Measured D]

/-- Upper cut for a point, independent of presentation by `lower`. -/
def Panel.slice (P : Panel Ω C D) (X : C) (z : BookPoint Ω) (t : ℝ) : Sb (P.J X) :=
  Classical.epsilon fun S =>
    ∀ {ι : Type} [Fintype ι] (p : Page Ω ι) (x : ι → ℝ),
      z = p.point x → S = ((P.proj p x t).app X).range

end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# A slice corollary of the finite fibers lemma

On a Zariski open set U in a vector space E, let R be an equivalence. There are some
polynomial motions of each x through equivalent points; write W(x) for directions we know
are tangent to these motions. We have observations `obs` that are constant on equivalence
classes; locally we can choose period lifts of `obs`, horizontal along lines. Finally,
assume a local infinitesimal Torelli statement: if a direction at x is invisible to the
period derivative then it belongs to W(x).

Then for any target flag β only finitely many classes attain β in their observations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def LineTest (M : Model V) (F : E → Fil V) (x : E) : Prop :=
  M.Positive (F x) ∧ ∀ d : E, Horizontal (fun t : ℂ => F (x + t • d)) 0

def InvisibleLe (F : E → Fil V) (x : E) (W : Submodule ℂ E) : Prop :=
  ∀ d : E, 1 ∈ invisible (fun t : ℂ => F (x + t • d)) 0 → d ∈ W

/-- The parameter set is Zariski open in some linear coordinates. -/
def ParamOpen (U : Set E) : Prop :=
  ∃ (ι : Type) (b : E ≃ₗ[ℂ] (ι → ℂ)), Finite ι ∧ ∀ x ∈ U, ∃ p : MvPolynomial ι ℂ,
    p.eval (b x) ≠ 0 ∧ ∀ y, p.eval (b y) ≠ 0 → y ∈ U

/-- Existence of polynomially parameterized motions. -/
def Motions (U : Set E) (R : E → E → Prop) (W : E → Submodule ℂ E) : Prop :=
  ∀ x ∈ U, ∃ (ι : Type) (_ : Fintype ι) (p : MvPolynomial ι ℂ)
      (a : ι → ℂ) (f : (ι → ℂ) → E),
    (∀ l : E →ₗ[ℂ] ℂ, ∃ q : MvPolynomial ι ℂ, ∀ t, q.eval t = l (f t)) ∧
    f a = x ∧ p.eval a ≠ 0 ∧
    (∀ t, p.eval t ≠ 0 → f t ∈ U ∧ R x (f t)) ∧
    W x ≤ LinearMap.range (fderiv ℂ f a).toLinearMap

structure Slice.{u} : Prop where
  iso_finite {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      (M : Model V) (F G : Fil V) (pos : M.Positive F) :
    {g : V ≃ₗ[ℂ] V | (∀ u v, M.h (g u) (g v) = M.h u v) ∧
      (∀ v, g v ∈ M.Λ ↔ v ∈ M.Λ) ∧
      ∀ p v, g v ∈ G p ↔ v ∈ F p}.Finite
  line_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      (M : Model V) (F : E → Fil V) (x : E) (W : Submodule ℂ E)
      (test : ∀ᶠ y in 𝓝 x, LineTest M F y)
      (torelli : InvisibleLe F x W)
      (d e : E) (agree : ∀ᶠ t : ℂ in 𝓝 0, F (x + t • d) = F (x + t • e)) :
    d - e ∈ W
  finite_classes
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      (U : Set E) (R : E → E → Prop) (W : E → Submodule ℂ E)
      (open_ : ParamOpen U)
      (rel : Equivalence (fun x y : U => R x y))
      (mot : Motions U R W)
      (M : Model V) (obs : E → Set (Fil V))
      (inv : ∀ x ∈ U, ∀ y ∈ U, R x y → obs x = obs y)
      (lift : ∀ x ∈ U, (∀ᶠ y in 𝓝 x, obs y = ∅) ∨
        ∃ F, (∀ᶠ y in 𝓝 x, LineTest M F y ∧ obs y = M.orbit (F y)) ∧ InvisibleLe F x (W x))
      (β : Fil V) :
    ∃ S ⊆ U, S.Finite ∧ ∀ x ∈ U, β ∈ obs x → ∃ y ∈ S, R x y

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

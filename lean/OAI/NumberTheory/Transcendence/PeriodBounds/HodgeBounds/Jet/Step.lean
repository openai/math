module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Parts
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Gate
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor
public import OAI.NumberTheory.Transcendence.Basic

/-!
# Frames over the full torsor; arithmetic step

*Arithmetic estimates*, H.4(a) and K.3.1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems
open scoped PowerSeries

variable {A G R : Type} [CommRing A] [Group G] [CommRing R]
variable (C : PuncturedLineData A) (F : Torsor C.B G)

/-- Base elements in the torsor ring. -/
def origin : A →+* F := (algebraMap C.B F).comp (algebraMap A C.B)

/-- Affine coordinate pulled back to the torsor. -/
def coord : F := algebraMap C.B F C.w

/-- Evaluate a regular function with algebraic coefficients. Purely a
finite-sum presentation. If S is an algebra over a common coefficient
field and x is a ring hom agreeing with σ there, this identifies with
evaluating the tensor. -/
def price {S : Type} (σ : qbar →+* R) (x : S → R)
    (es : List (qbar × S)) : R :=
  (es.map fun p => σ p.1 * x p.2).sum

/-- Parts with explicit algebraic coefficients on the torsor. -/
abbrev Kit := Parts G (List (qbar × F))

section
variable [Algebra ℚ A]

/-- For a fiber-specialized frame (`vary = false`), use the
specialization b. For a family frame, only require the compatibility on
algebraic constants (e.g., coefficients in a number field including the
field of definition of the family). -/
def LinesUp (b : A →+* qbar) (vary : Bool) (σ : qbar →+* R) (x : F →+* R) : Prop :=
  ∀ a : A, (vary = true → IsAlgebraic ℚ a) → x (origin C F a) = σ (b a)

/-- F, F' satisfy the group algebra laws over the indicated fiber or
family (over the chosen algebraic constants); on the **whole** torsor.
Tested on points over *all* commutative rings in `Type`, not just geometric points. -/
def Ready [Fintype G] (fr : Kit C F) (b : A →+* qbar) (vary : Bool) : Prop :=
  ∀ {R : Type} [CommRing R] (σ : qbar →+* R) (x : F →+* R), LinesUp C F b vary σ x →
    fr.Sound (price σ x) ∧ ∀ g, fr.Deck g (price σ x) (price σ (F.push g x))

end

/-- Taylor expansion at x, variable scaled by δ. -/
structure IsSlide (x : F →+* R) (δ : R) (s : F →+* R⟦X⟧) : Prop where
  center (t : F) : PowerSeries.constantCoeff (s t) = x t
  base (a : A) : s (origin C F a) = PowerSeries.C (x (origin C F a))
  w : s (coord C F) =
    PowerSeries.C (x (coord C F)) + PowerSeries.C δ * PowerSeries.X

open Classical in
/-- Taylor expansion operator. Specified via `IsSlide`. -/
def slide (x : F →+* R) (δ : R) : F →+* R⟦X⟧ :=
  if h : ∃ s, IsSlide C F x δ s then h.choose else PowerSeries.C.comp x

def cut (σ : qbar →+* R) (x : F →+* R) (δ : R) : List (qbar × F) → R⟦X⟧ :=
  price (PowerSeries.C.comp σ) (slide C F x δ)

variable {U : Type} [Fintype G] [Fintype U] [DecidableEq U]

/-- Arithmetic step, over any ring with the assignments. For K
(`normalize = true`) use x(p)+δ·z as original coordinate,
δ = x(q)−x(p), and jets in z at 0 and 1. No division; specializes
even to coincident endpoints. For H (false) use z=x−x(p). -/
def step (fr : Kit C F) (σ : qbar →+* R) (ρ : G → Equiv.Perm U)
    (p q : F →+* R) (normalize : Bool) (d m : ℕ) :
    Matrix (U × Fin d) (U × Fin d) R :=
  let δ := q (coord C F) - p (coord C F)
  let a := if normalize then δ else (1 : R)
  Lift.gate d m (if normalize then 1 else δ)
    (fr.col ρ (cut C F σ p a)) (fr.row ρ (cut C F σ q a))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

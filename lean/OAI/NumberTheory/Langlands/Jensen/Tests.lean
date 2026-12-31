module

public import OAI.NumberTheory.Langlands.BLine.Harm
public import OAI.NumberTheory.Langlands.Rack.Defs
public import OAI.NumberTheory.Langlands.Rack.Side

/-!
# Word tests

Paper 1, Definition calculus:primitives. In an LMS on rows.
The curve hypothesis (on an open set) asks for a call test for
each tensor word against each finite join of its shifted samples.
The finite hypothesis is a one-sided order test against the terminals.
Each can equivalently be run with the opposite order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Jensen

open Rack BLine

variable {C : Ac} [Tensor C] [Rows C]
variable {Ω : Type*}

/--
Tensor words in the given generators. Nonempty:
the empty word case of the test follows from elementary convexity.
-/
inductive Word (S : LMS C) (g : Gens S Ω) :
    ∀ {A : Row C}, (Ω → S A) → Prop
  | var {A} {x} (hx : x ∈ g A) : Word S g x
  | mul {A B} {x : Ω → S A} {y : Ω → S B} (hx : Word S g x) (hy : Word S g y) :
      Word S g (fun t ↦ S.mul (x t) (y t))

/-- A join (or meet) of a nonempty finite list of shifted samples. -/
inductive Anchor {X : Type*} [Lattice X] [Ranked X] [BT X]
    (U : Set Ω) (s : Side) (x : Ω → X) :
    X → Prop
  | sample {z} (hz : z ∈ U) (a) : Anchor U s x (shift (x z) a)
  | bound {y z} (hy : Anchor U s x y) (hz : Anchor U s x z) :
      Anchor U s x (s.bound y z)

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The sample gap test on an open set. -/
def SampleTestOn (S : LMS C) (U : Set (BLine K)) (g : Gens S K)
    (s : Side := .pos) : Prop :=
  ∀ ⦃A⦄ ⦃x : K → S A⦄, Word S g x →
    ∀ ⦃y⦄, Anchor (pt ⁻¹' U) s x y →
      ∀ p ∈ U, ∀ ⦃h⦄, HarmAt p h → WPSHAt p (fun z ↦ s.gap (shift (x z) (h z)) y)

/-- A finite-terminal test, shifts independently prescribable on terminals. -/
structure FiniteTest (J : JensenTest Ω) (t : Finset Ω) : Prop where
  nonempty : t.Nonempty
  mean (f g : Ω → ℝ) : (∀ z ∈ t, f z = g z) → J.source f = J.source g
  free (f : Ω → ℝ) : ∃ h ∈ J.h, ∀ z ∈ t, h z = f z

/-- The order test. The shifted center lies below the join of shifted
terminals (written universally against upper bounds), or dually. -/
def OrderTest (J : JensenTest Ω) (t : Finset Ω)
    (S : LMS C) (g : Gens S Ω) (s : Side := .pos) : Prop :=
  ∀ ⦃A⦄ ⦃x : Ω → S A⦄, Word S g x → ∀ ⦃h⦄, h ∈ J.h →
    ∀ y, (∀ z ∈ t, s.LE (shift (x z) (h z)) y) →
      s.LE (shift (x J.center) (h J.center)) y

end OAI.NumberTheory.Langlands.Jensen

module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Betti
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite

/-!
# AJ source: cycles homologous to zero

Class on Chow, integral and rational. Main definition `nullCycles`.

We use cells in our statements. In particular see:
* `Cell.singleB` identifying `HB` of a singleton with ordinary singular cohomology;
* `Cell.pairB` for relative (here supported);
* `Cell.singleB_pullB`, `Cell.pairB_δB`, `Cell.πH_pairB` for the maps in
  the relative sequence.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Cell
open scoped TensorProduct

variable {k : Type} [Field k] (X : SchFT k) (a : ℕ) (s : k →+* ℂ)

/-- Degree in which the intermediate Jacobian is taken. -/
abbrev degree (a : ℕ) : ℤ := 2*a - 1

lemma next_degree (a : ℕ) : degree a + 1 = 2*a := sub_add_cancel ..

/-- Restriction arrow (for use via pullback). -/
abbrev inclOpen (Z : Closeds X.X) : single (X.complSub Z) ⟶ single X :=
  singleMap (X.complImm Z)

/-- Cell for cohomology supported on Z. -/
abbrev supp (Z : Closeds X.X) := pair (X.complImm Z)

/-- Forget-support arrow (for use via pullback). -/
abbrev dropSupp (Z : Closeds X.X) : single X ⟶ supp X Z :=
  inCone (inclOpen X Z)

section
variable {X a}

structure Support (c : X.Cycles a) (Z : Closeds X.X) : Prop where
  le : c.support ≤ Z
  ge : X.CodimGE a Z

lemma Support.canonical (c : X.Cycles a) : Support c c.support :=
  ⟨le_rfl, c.codimGE⟩

/-- Integral geometric Betti class supported on Z. -/
def supported (c : X.Cycles a) (Z : Closeds X.X) :
    (supp X Z).HB (Sp.pt s) ℤ (2*a) :=
  (pairB (Sp.pt s) ℤ (2*a) _).symm (c.bettiClass s Z)

/-- Lift in integral Betti cohomology of the complement, i.e. residue
equal to the supported class. -/
def BettiLift (c : X.Cycles a) (Z : Closeds X.X)
    (u : (single (X.complSub Z)).HB (Sp.pt s) ℤ (degree a)) : Prop :=
  δB (Sp.pt s) ℤ (inclOpen X Z) (next_degree a) u = supported s c Z

end

/-- Characterizing the integral geometric Betti class on Chow. -/
def ClassLaw (f : X.Chow a →ₗ[ℤ] (single X).HB (Sp.pt s) ℤ (2*a)) : Prop :=
  ∀ (c : X.Cycles a) (Z : Closeds X.X), Support c Z →
    f (X.chow a c) =
      pullB (Sp.pt s) ℤ (2*a) (dropSupp X Z) (supported s c Z)

variable {X a s} in
lemma ClassLaw.unique {f g} (hf : ClassLaw X a s f) (hg : ClassLaw X a s g) :
    f = g := LinearMap.ext <| (X.chow_surjective a).forall.mpr fun c =>
  (hf c _ (.canonical c)).trans (hg c _ (.canonical c)).symm

/-- Integral geometric Betti class on Chow. Totalized. -/
def cycleClass : X.Chow a →ₗ[ℤ] (single X).HB (Sp.pt s) ℤ (2*a) :=
  Classical.epsilon (ClassLaw X a s)

/-- Rational geometric Betti class on Chow with rational coefficients. -/
def rationalClass : ℚ ⊗[ℤ] X.Chow a →ₗ[ℚ] (single X).HB (Sp.pt s) ℚ (2*a) :=
  ((single X).castB (Sp.pt s) (2*a) ℤ ℚ ∘ₗ cycleClass X a s).liftBaseChange ℚ

/-- The group C_ℤ. -/
def nullCycles : Submodule ℤ (X.Chow a) :=
  ⨅ t : k →+* ℂ, (cycleClass X a t).ker

variable {X a} in
/-- A cycle representing an element of C_ℤ, with a support. -/
structure Represents (x : nullCycles X a) (c : X.Cycles a) (Z : Closeds X.X) : Prop where
  chow : X.chow a c = x
  supp : Support c Z

lemma exists_represents (x : nullCycles X a) :
    ∃ c Z, Represents x c Z := by
  obtain ⟨c,hc⟩ := X.chow_surjective a x
  exact ⟨c, _, hc, .canonical c⟩

/-- Properties at each embedding. -/
structure ClassClaims : Prop where
  classLaw : ClassLaw X a s (cycleClass X a s)
  ker : (cycleClass X a s).ker = nullCycles X a
  flat : Function.Injective ((nullCycles X a).subtype.baseChange ℚ)
  kerQ : (rationalClass X a s).ker = (nullCycles X a).baseChange ℚ
  lift (x : nullCycles X a) (c Z) : Represents x c Z → ∃ u, BettiLift s c Z u

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

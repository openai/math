module

public import OAI.NumberTheory.Transcendence.Arith.Galois
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Archimedean comparison on a subquotient (paper 3, thm:R2)

We will prove the property here for any path-generated system `X`. The
quantitative bound will hold unconditionally on any row of such a system;
and for the qualitative result we relax the paper's hypotheses:
we need no field of definition for the torsor; and infinitely many residual
primes suffice (no density condition).

How we present the hypotheses:

* We give a basis of the subquotient lattice by an integer matrix `s` of
  lifts to the ambient Betti lattice. We give the induced comparison row
  using any extension α of the de Rham subquotient form to the ambient
  de Rham space (so our row is α `X.P` s). It suffices that the resulting
  α `X.P` annihilate k, the sublattice quotiented out.
* The residual action `A` on that quotient is given in the basis above:
  by definition it intertwines the residual action on the ambient space modulo
  k mod p. In the paper's more specific setting, `s` defines the identification
  of the quotient lattice with a standard lattice, hence of the quotient
  after reduction with a standard mod p space (reduction is exact for saturated
  inclusions), and intertwining modulo k then just expresses the definition of
  the induced action.
* E is given via any ℚ-spanning subset consisting of integral matrices.
  By definition of reduction of E, all such matrices reduce into that
  reduction. We get the result for every h in the complex span of E; in
  particular for every element of H(ℂ) in the paper's setting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.R2

open Matrix Groups Arith.Local

variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
variable {K : IntermediateField ℚ ℂ} {S : Set Nat.Primes}
variable (X : RSys qbar (↥S × ↥(GK K)) n)

/-- Ambient comparison row. -/
def row (α : n → qbar) : n → ℂ :=
  (fun i => (α i : ℂ)) ᵥ* X.P.val

/-- Test row (induced on subquotient). -/
def test (α : n → qbar) (s : Matrix n m ℤ) : m → ℂ :=
  row X α ᵥ* s.map (Int.castRingHom ℂ)

def Residual (s : Matrix n m ℤ) (k : Set (n → ℤ)) (E : Set (Matrix m m ℤ))
    {L : IntermediateField ℚ ℂ} (h : K ≤ L) (p : Nat.Primes) : Prop :=
  haveI : Fact p.val.Prime := ⟨p.2⟩
  ∃ (hp : p ∈ S) (A : GK L → Matrix m m (ZMod p)),
    (∀ σ, ∃ T : Matrix n n ℤ_[p.val],
      T.map (stdEmbInt p) = (X.T (⟨p, hp⟩, Subgroup.inclusion (GK_antitone h) σ)).val ∧
      ∀ v, ∃ w ∈ k, let Sp := s.map (Int.castRingHom (ZMod p))
        T.map PadicInt.toZMod *ᵥ (Sp *ᵥ v) - Sp *ᵥ (A σ *ᵥ v) = fun i => (w i : ZMod p)) ∧
    ∀ e ∈ E, e.map (Int.castRingHom (ZMod p)) ∈ Submodule.span (ZMod p) (Set.range A)

/-- Cofinally often (in the field of definition), for infinitely many primes. -/
def OftenResidual (s : Matrix n m ℤ) (k : Set (n → ℤ)) (E : Set (Matrix m m ℤ)) : Prop :=
  ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (h : K ≤ L),
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (g : L ≤ M),
      Set.Infinite {p | Residual X s k E (h.trans g) p}

def Qualitative : Prop :=
  ∀ (m : Type) [Fintype m] (α : n → qbar) (s : Matrix n m ℤ)
    (k : Set (n → ℤ)) (E : Set (Matrix m m ℤ)),
    (∀ w ∈ k, row X α ⬝ᵥ (fun i => (w i : ℂ)) = 0) →
    OftenResidual X s k E →
    ∀ v : m → ℤ, test X α s ⬝ᵥ (fun i => (v i : ℂ)) = 0 →
    ∀ h ∈ Submodule.span ℂ ((fun e => Matrix.map e (Int.castRingHom ℂ)) '' E),
      test X α s ⬝ᵥ (h *ᵥ fun i => (v i : ℂ)) = 0

def Quantitative : Prop :=
  ∀ (m : Type) [Fintype m] (α : n → qbar) (s : Matrix n m ℤ),
    ∃ c : ℝ, 0 < c ∧ ∀ J : ℝ, 2 ≤ J →
      ∀ v : m → ℤ, ‖v‖ ≤ (2:ℝ)^J →
      let z := test X α s ⬝ᵥ (fun i => (v i : ℂ))
      z ≠ 0 → (2:ℝ)^(-((2:ℝ)^(J^c))) ≤ ‖z‖

end OAI.NumberTheory.Transcendence.Exponential.R2

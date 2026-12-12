module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Conclusions on a Riemann–Roch instruction

Templates shared between statement and proof.

* `Instruction`: arithmetic instruction on the main space and its approximation.
* `Sensitive`: how well an instruction can be approximated by something acting
  away from a given register (“cheap”), up to low rank.
* `Model` and `Represents`: polynomial matrices convenient for specifying
  transportation at a finite place, and testing sensitivity at infinity.

Vector spaces given by bases. All matrices act on columns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR

open Matrix MatrixApprox Arith
open Real (exp log)
open scoped Kronecker Matrix.Norms.Frobenius

/-- Simultaneous affine height and local bounds on a tuple of finite range.
Logarithms to base e. -/
structure Sized {ι : Type*} (x : ι → qbar) (h : ℝ) : Prop where
  height : affineHeight x ≤ h
  loc (v : Emb qbar) (i : ι) : v.abv (x i) ≤ exp h

/-- Matrices on main space and jet register (the latter indexed by `Fin L`). -/
abbrev Gate (V : Type) (L : ℕ) (k : Type*) :=
  Matrix (V × Fin L) (V × Fin L) k

variable {V W U : Type} {L : ℕ}

/-- The unconditional part of the conclusion on the instruction. -/
structure Instruction [Fintype V] (K : Subfield qbar) (σ : qbar →+* ℂ)
    (M : Matrix V V ℂ) (R : ℝ) (c : ℕ) (I : Gate V L qbar) : Prop where
  over (i j) : I i j ∈ K
  size : Sized (fun p : _ × _ => I p.1 p.2) (L * R^c)
  accuracy : ‖I.map σ - M ⊗ₖ 1‖ ≤ exp (-L)

/-- Amplify a jet matrix by an identity factor on the left, keeping jets on the right. -/
def amplify {D E D' E' k : Type*} [CommSemiring k] (W : Type*) [DecidableEq W]
    (M : Matrix (D × E) (D' × E') k) :
    Matrix ((W × D) × E) ((W × D') × E') k :=
  reindex (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm (1 ⊗ₖ M)

/-- Sensitivity conclusion, at any given coordinates.

`Q` is a precision scale, e.g. `L`. Note the **absolute** rank bound;
divide by `L * card V` to get relative rank. -/
def Sensitive [Fintype V] [Fintype W] [DecidableEq W] [Fintype U]
    (P R : ℝ) (c : ℕ) (Q : ℝ)
    (I : Gate V L ℂ) (C : Coord (W × U) V ℂ) (τ : ℝ) : Prop :=
  ∃ J : Gate U L ℂ, ‖J‖ ≤ exp (Q * R^c) ∧
    ∀ B : ℝ, Q ≤ B → ∃ Z : Gate (W × U) L ℂ,
      ‖Z‖ ≤ exp (Q * R^c) ∧
      Z.rank ≤ (√P + τ * B * R^c * (1 + log B)) * (Fintype.card V : ℝ) ∧
      ‖(C.mat ⊗ₖ 1) * I * (C.inv ⊗ₖ 1) - amplify W J - Z‖ ≤ exp (-B)

variable {ι : Type}

structure PolySize (K : Subfield qbar) (d : ℕ) (h : ℝ)
    (A : Matrix W V (MvPolynomial ι qbar)) : Prop where
  over (i j e) : (A i j).coeff e ∈ K
  size : Sized (fun p : _ × _ × _ => (A p.1 p.2.1).coeff p.2.2) h
  degree (i j) : (A i j).totalDegree ≤ d

/-- Representatives for transport and inverse transport on `V`.
May encode a choice of sheet matching. -/
structure Model (V ι : Type) where
  fwd : Matrix V V (MvPolynomial ι qbar)
  bwd : Matrix V V (MvPolynomial ι qbar)

structure Model.Light [Fintype ι] (T : Model V ι) (K : Subfield qbar)
    (P : ℝ) (d : ℕ) : Prop where
  fwd : PolySize K d (√P) T.fwd
  bwd : PolySize K d (√P) T.bwd
  degree : d ≤ √P
  card : Fintype.card ι ≤ √P

def Model.Represents [Fintype V] {k : Type*} [CommSemiring k]
    (T : Model V ι) (σ : qbar →+* k) (x : ι → k) (t : Coord V V k) : Prop :=
  T.fwd.map (MvPolynomial.eval₂Hom σ x) = t.mat ∧
  T.bwd.map (MvPolynomial.eval₂Hom σ x) = t.inv

end OAI.NumberTheory.Transcendence.Exponential.RR

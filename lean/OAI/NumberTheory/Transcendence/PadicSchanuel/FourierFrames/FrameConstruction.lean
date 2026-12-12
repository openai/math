module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.PolynomialFlags
public import OAI.LinearAlgebra.Matrix.Toeplitz
public import OAI.Analysis.Fourier.SpectralProjectors
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Finite Fourier frames and jet transport

Additive characters split the permutation actions on sheet labels into spectral projectors.
Evaluating their generating matrices at chosen radical branches gives the frame. Truncated
multiplication and Taylor translation then give transport between two endpoints.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

open OAI.LinearAlgebra.Matrix (truncatedMul translateJet)

open OAI.Analysis.Fourier
open Polylogarithm Matrix PolyAction PowerSeries
open Equiv (Perm)
open scoped Kronecker

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}
variable {m : Type} {A : Type*}
variable [DecidableEq m] [CommSemiring A] [Algebra ℂ A]

/-- Scalar root coordinates for one endpoint. -/
@[ext] structure EndpointRoots (s : Shape) (c : s.Code) (i : s.Q) (N : ℕ) where
  r : s.Q → ℂ
  w : s.Sheet c i (ZMod N) → ℂ

/-- Scalar roots are nonzero and compatible. -/
structure EndpointRoots.Good (a : EndpointRoots s c i N) (ζ : ℂ) : Prop where
  r_ne : ∀ j, a.r j ≠ 0
  w_ne : ∀ e, a.w e ≠ 0
  w_pow : ∀ e, (a.w e) ^ N = 1 - ζ ^ (-e.2).val * monoEval e.1.val a.r

/-- Expansion data at one endpoint. -/
@[ext] structure EndpointSeries (s : Shape) (c : s.Code) (i : s.Q) (N : ℕ) where
  x : ℂ
  v : s.Q → (PowerSeries ℂ)ˣ
  w : s.Sheet c i (ZMod N) → (PowerSeries ℂ)ˣ

/-- Choose a power root with prescribed constant (fallback one). -/
def rootSeries (N : ℕ) (f : PowerSeries ℂ) (z : ℂ) : (PowerSeries ℂ)ˣ := by
  classical
  exact if h : ∃ y : (PowerSeries ℂ)ˣ, constantCoeff y.val = z ∧ y.val ^ N = f
    then h.choose else 1

/-- Expand scalar root coordinates at the center `a.r i ^ N`,
in the additive variable. -/
def EndpointRoots.expand (a : EndpointRoots s c i N) (ζ : ℂ) : EndpointSeries s c i N :=
  let v := fun j => rootSeries N (C (a.r j ^ N) + if j = i then X else 0) (a.r j)
  { x := a.r i ^ N
    v := v
    w := fun e => rootSeries N (1 - C (ζ ^ (-e.2).val) *
      monoEval e.1.val (fun j => (v j).val)) (a.w e) }

@[simp] lemma EndpointRoots.expand_x (a : EndpointRoots s c i N) (ζ : ℂ) : (a.expand ζ).x = a.r i ^ N := rfl

variable [NeZero N]

variable [Fintype m]

section
variable (p : GL s.Wire (ZMod N) →* Perm m)

def sheetAction (c : s.Code) (i : s.Q) (d : s.Sheet c i (ZMod N) → ZMod N) : Perm m :=
  p (s.G c i d)

def translationAction (i : s.Q) (d : Unit → ZMod N) : Perm m :=
  p (s.trans (Pi.single i (d ())))

def frameMatrix (ζ : ℂ) (r : A) (w : s.Sheet c i (ZMod N) → A) : Matrix m m A :=
  characterMatrix ζ (sheetAction p c i) w * characterMatrix ζ (translationAction p i) (fun _ => r)

def frameMatrixInv [Inv A] (ζ : ℂ) (r : A) (w : s.Sheet c i (ZMod N) → A) : Matrix m m A :=
  characterMatrix ζ (translationAction p i) (fun _ => r⁻¹) * characterMatrix ζ (sheetAction p c i) w⁻¹

end

variable (D : ℕ) (p : GL s.Wire (ZMod N) →* Perm m) (ζ : ℂ)

/-- From endpoint `a` to endpoint `b`. -/
def transitionMatrix (a b : EndpointSeries s c i N) : Matrix (Fin D × m) (Fin D × m) ℂ :=
  truncatedMul D (frameMatrix p ζ (b.v i).val (fun e => (b.w e).val)) *
  translateJet m D (b.x - a.x) *
  truncatedMul D (frameMatrixInv p ζ (a.v i).val (fun e => (a.w e).val))

/-- `gate` as a unit (fallback one). -/
def transitionUnit (a b : EndpointSeries s c i N) : GL (Fin D × m) ℂ := by
  classical
  exact if h : IsUnit (transitionMatrix D p ζ a b) then h.unit else 1

def rootTransport (a b : EndpointRoots s c i N) : GL (Fin D × m) ℂ :=
  transitionUnit D p ζ (a.expand ζ) (b.expand ζ)

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

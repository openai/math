module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat

/-!
# Packet setup: ε deformation, and unipotent shifts

Common to §§B,V of paper 1. These are the interfaces for inserting a
space of variables in the constant top, varying one direction using ε;
and for translating all free variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open scoped Matrix

/-- The fixed part of the deformation of a space of variables. -/
structure Warp (T U : Type) where
  r : ℕ
  slopes : Matrix T U ℚ

variable {T U R : Type} [Fintype U]

/-- An ε-parametrized translate of a fixed space. Explicit scalar map to
avoid coherence issues over the many series rings in the proof. -/
def Warp.z [CommRing R] (W : Warp T U) (b : T → ℚ) (ι : ℚ →+* R)
    (u : U → R) (ε : R) : T → R :=
  fun t => (∑ i, ι (W.slopes t i) * u i) + ε ^ W.r * ι (b t)

/-- A grid with w values per axis; first coordinate indexes ε-values. -/
abbrev Grid (U : Type) (w : ℕ) := Fin w × (U → Fin w)

/-- Labels at all grid points, ε spacing σ, unit spacing elsewhere. -/
def Warp.grid (W : Warp T U) (w : ℕ) (b : T → ℚ) (σ : ℂ) (g : Grid U w) : T → ℂ :=
  W.z b (algebraMap ℚ ℂ) (fun i => ↑(g.2 i).val) (σ * g.1.val)


lemma Warp.map_z {S : Type} [CommRing R] [CommRing S]
    (W : Warp T U) (b : T → ℚ) (f : R →+* S) (ι : ℚ →+* R) (κ : ℚ →+* S)
    (u : U → R) (ε : R) (t : T) :
    f (W.z b ι u ε t) = W.z b κ (f ∘ u) (f ε) t := by
  rw [Subsingleton.elim κ (f.comp ι)]
  simp [Warp.z]

/-- A triangular polynomial representation of an additive group over ℤ.

Entries on output row i and column j may be nonzero below the diagonal
in order of decreasing wt. Weights decreasing correspond to lower-order terms. The
leading term is one of highest weight. -/
structure Unipotent (H J : Type) [Fintype J] [DecidableEq J] where
  wt : J → ℤ
  atX : ∀ {R : Type} [CommRing R], (H → R) → Matrix J J R
  map_atX {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x) :
    (atX x).map f = atX (f ∘ x)
  zero {R : Type} [CommRing R] : atX (0 : H → R) = 1
  add {R : Type} [CommRing R] (x y : H → R) :
    atX (x + y) = atX x * atX y
  diag {R : Type} [CommRing R] (x : H → R) (i) :
    atX x i i = 1
  offDiag {R : Type} [CommRing R] (x : H → R) {i j} :
    i ≠ j → wt j ≤ wt i → atX x i j = 0


namespace Unipotent

variable {H J : Type} [Fintype J] [DecidableEq J] (ρ : Unipotent H J) [CommRing R]

open MvPolynomial

def poly : Matrix J J (MvPolynomial H ℤ) := ρ.atX X

lemma eval_poly (x : H → R) :
    ρ.poly.map (eval₂Hom (Int.castRingHom R) x) = ρ.atX x := by
  rw [poly, map_atX]
  apply congrArg
  ext i
  simp

def dual : Unipotent H J where
  wt i := -ρ.wt i
  atX x := (ρ.atX (-x))ᵀ
  map_atX f x := by
    rw [Matrix.transpose_map, ρ.map_atX, show f ∘ (-x) = -(f ∘ x) by ext; simp]
  zero := by intros; rw [neg_zero, ρ.zero, Matrix.transpose_one]
  add x y := by rw [neg_add_rev, ρ.add, Matrix.transpose_mul]
  diag x := ρ.diag (-x)
  offDiag := by intro _ _ x _ _ h h'; exact ρ.offDiag (-x) (Ne.symm h) (neg_le_neg_iff.mp h')

lemma transpose_dual (x : H → R) : (ρ.dual.atX x)ᵀ = ρ.atX (-x) := rfl

end Unipotent

end OAI.NumberTheory.Transcendence.MumfordTate.B

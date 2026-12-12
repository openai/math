module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# Simultaneous frames for weight and Hodge filtrations

The frame determines idempotent projectors onto both filtrations. Its
comparison with a realization system commutes with extension of scalars.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-- Simultaneous splitting of two filtrations, in coordinates. -/
structure BifiltrationFrame (n A : Type) [DecidableEq n] [Fintype n] [CommRing A] where
  basis : GL n A
  w : n → ℤ
  p : n → ℤ

namespace BifiltrationFrame

variable {n A : Type} [DecidableEq n] [Fintype n] [CommRing A] (b : BifiltrationFrame n A)

def projector (s : n → Prop) [DecidablePred s] : Matrix n n A :=
  b.basis.val * diagonal (fun i => if s i then 1 else 0) * (b.basis⁻¹).val

def W (j : ℤ) : Matrix n n A := b.projector (fun i => b.w i ≤ j)

def F (j : ℤ) : Matrix n n A := b.projector (fun i => j ≤ b.p i)

/-- W and F read correctly after extending scalars (in de Rham coordinates). -/
structure Realizes (X : RSys ⊤ HT n) (x : A →+* ℂ) : Prop where
  weight (j : ℤ) : X.dRSub (X.W id j) = LinearMap.range ((b.W j).map x).mulVecLin
  hodge (j : ℤ) : X.dRSub (X.F id j) = LinearMap.range ((b.F j).map x).mulVecLin

variable {B : Type} [CommRing B]

theorem projector_idempotent (s : n → Prop) [DecidablePred s] :
    IsIdempotentElem (b.projector s) := by
  rw [IsIdempotentElem, projector, mul_assoc, ← mul_assoc (b.basis⁻¹).val,
    ← mul_assoc (b.basis⁻¹).val, Units.inv_mul, one_mul, ← mul_assoc, mul_assoc _ (diagonal _) (diagonal _),
    diagonal_mul_diagonal]
  have e : (fun i => (if s i then 1 else 0 : A) * if s i then 1 else 0)
      = (fun i => if s i then 1 else 0) := funext fun i => by
        split <;> simp
  rw [e]

theorem F_idempotent (j : ℤ) :
    IsIdempotentElem (b.F j) := b.projector_idempotent _

theorem W_idempotent (j : ℤ) :
    IsIdempotentElem (b.W j) := b.projector_idempotent _

def map (f : A →+* B) : BifiltrationFrame n B :=
  ⟨GeneralLinearGroup.map f b.basis, b.w, b.p⟩

theorem map_projector (f : A →+* B) (s : n → Prop) [DecidablePred s] :
    (b.map f).projector s = (b.projector s).map f := by
  rw [projector, projector, Matrix.map_mul, Matrix.map_mul, diagonal_map]
  · simp only [apply_ite f, map_one, map_zero]; rfl
  · exact map_zero _

theorem realizes_map_iff (f : A →+* B) (X : RSys ⊤ HT n) (x : B →+* ℂ) :
    (b.map f).Realizes X x ↔ b.Realizes X (x.comp f) := by
  cases b
  constructor <;> intro h <;> constructor
  · intro j
    rw [h.weight, W, map_projector]
    rfl
  · intro j
    rw [h.hodge, F, map_projector]
    rfl
  · intro j
    rw [h.weight, W, W, map_projector]
    rfl
  · intro j
    rw [h.hodge, F, F, map_projector]
    rfl

end BifiltrationFrame
end OAI.NumberTheory.Transcendence.Groups

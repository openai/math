module

public import OAI.NumberTheory.PadicHodge.WeakAdmissibility
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift

/-!
# FlagInterpolation: flags (definitions)

For Estimates §§5,9 and related arguments, *Arithmetic estimates* and *p-adic Schanuel*.

 Substantial reuse and adaptation of earlier work in FlagInterpolation;
see also the notes on FlagInterpolation for credits. Here compare in particular
`OAI.NumberTheory.Transcendence.MumfordTate.Spec.Filtration`, `OAI.NumberTheory.Transcendence.MumfordTate.Spec.push`, `OAI.NumberTheory.Transcendence.Schanuel.Specialization`, and
`OAI.NumberTheory.PadicHodge.Color.HodgeNumber` (we use exactly their definition of height
`hodgeNumber`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open Matrix

/-- Higher degree, smaller subspace. Like `OAI.NumberTheory.Transcendence.MumfordTate.Spec.Filtration`, generalized field.
This type is for raw data; see `Fits`. -/
abbrev Tape (R I : Type*) [Field R] := ℤ → Submodule R (I → R)

variable {R I J : Type*} [Field R]

/-- Descending exhaustive separated filtration, graded degrees in [-N,N]. -/
structure Fits (N : ℕ) (F : Tape R I) : Prop where
  anti : Antitone F
  lo : F (-(N:ℤ)) = ⊤
  hi : F (N+1) = ⊥

/-- Degree function in range. -/
def InScale (N : ℕ) (d : I → ℤ) : Prop := ∀ i, -(N:ℤ) ≤ d i ∧ d i ≤ N

/-- Height (finsum of degree × graded dimension). -/
def ht (F : Tape R I) : ℤ := OAI.NumberTheory.PadicHodge.hodgeNumber F ⊤

/-- Coordinate tape. -/
def std (d : I → ℤ) : Tape R I :=
  fun p => Submodule.pi {i | d i < p} ⊥

/-- Direct sum. -/
def pairSpace (V : Submodule R (I → R)) (W : Submodule R (J → R)) :
    Submodule R (I ⊕ J → R) :=
  (V.prod W).comap (LinearEquiv.sumArrowLequivProdArrow I J R R).toLinearMap

def pairTape (F : Tape R I) (G : Tape R J) : Tape R (I ⊕ J) :=
  fun p => pairSpace (F p) (G p)

variable [Fintype I]

/-- Morphism ("filtered"). -/
def Maps (F : Tape R I) (G : Tape R J) (M : Matrix J I R) : Prop :=
  ∀ ⦃p : ℤ⦄ ⦃x : I → R⦄, x ∈ F p → M *ᵥ x ∈ G p

/-- Image tape. Like `OAI.NumberTheory.Transcendence.MumfordTate.Spec.push`. -/
def push (M : Matrix J I R) (F : Tape R I) : Tape R J :=
  fun p => (F p).map M.mulVecLin

/-- Preimage tape. -/
def pull (M : Matrix J I R) (G : Tape R J) : Tape R I :=
  fun p => (G p).comap M.mulVecLin

/-- Matrix of an adapted basis; columns of the given degrees. -/
structure Shows [DecidableEq I] (F : Tape R I) (d : I → ℤ) (M : Matrix I I R) : Prop where
  unit : IsUnit M
  eq : push M (std d) = F

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

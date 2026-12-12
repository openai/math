module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame

/-!
# Frames adapted to comparison jets

A submodule contains a jet when it contains the value of every iterated
coordinate derivative through a given order. A frame adapted to this jet
bounds the covector and its shifts in the dual degree filtration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods
open Schanuel.Specialization Matrix

variable {ι n : Type*} [Fintype ι] [DecidableEq ι]

/-- Iterated coordinate partials. -/
def iteratedCoordinateDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : List ι) (v : (ι → ℂ) → E) : (ι → ℂ) → E :=
  w.foldr (fun i f x => fderiv ℂ f x (Pi.single i 1)) v

variable [Fintype n]

def ContainsJet (x : ι → ℂ) (m : ℕ) (v : (ι → ℂ) → n → ℂ) (J : Submodule ℂ (n → ℂ)) : Prop :=
  ∀ w : List ι, w.length ≤ m → iteratedCoordinateDerivative w v x ∈ J

/-- Degrees bounded by a cap `a ≥ m`. The given covector belongs
to step `a` of the dual flag. Step `a-m` is contained in the
target `J`. -/
def JetAdaptedFrame [DecidableEq n] (m : ℕ) (v : n → ℂ) (J : Submodule ℂ (n → ℂ))
    (F : Frame n ℂ) : Prop :=
  ∃ a : ℕ, m ≤ a ∧
    (∀ i, F.degree i ≤ a) ∧
    (∀ i, F.degree i < a → (v ᵥ* F.mat) i = 0) ∧
    (∀ i, a ≤ F.degree i + m → F.coor i ∈ J)

end OAI.NumberTheory.Transcendence.IteratedPeriods

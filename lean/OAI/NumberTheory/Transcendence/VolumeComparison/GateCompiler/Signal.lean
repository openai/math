module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Basic

/-!
# Signals: calls and distance
References and credits as in `Syntax`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice

structure Signal where
  d : ℝ
  calls : Bool → ℝ → ℝ

structure Signal.Below (x y : Signal) (ε : ℝ) : Prop where
  d : x.d ≤ y.d + ε
  calls (b : Bool) (t : ℝ) : x.calls b t ≤ y.calls b t + ε

namespace Signal.Below

variable {x y z : Signal} {ε δ : ℝ}

lemma refl (x : Signal) : x.Below x 0 := ⟨by simp, by simp⟩

lemma trans (h : x.Below y ε) (g : y.Below z δ) : x.Below z (ε + δ) where
  d := by linarith only [h.d, g.d]
  calls b t := by linarith only [h.calls b t, g.calls b t]

lemma mono (h : x.Below y ε) (l : ε ≤ δ) : x.Below y δ where
  d := h.d.trans (by gcongr)
  calls b t := (h.calls b t).trans (by gcongr)

end Signal.Below

universe u
variable {X : Type u} [Lattice X] [Book X] [MetricSpace X]

/-- Distance and calls measured in signal units; `true` reads the reverse orientation. -/
def signalOf (x y : X) (R : ℝ) : Signal where
  d := dist x y / R
  calls b t := call (if b then y else x) (if b then x else y) (t * R) / R

end OAI.NumberTheory.Transcendence.VolumeComparison

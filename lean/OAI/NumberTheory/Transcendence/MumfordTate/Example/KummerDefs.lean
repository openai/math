module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Paths
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch

/-!
# Kummer system from geometric frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

/-- Frames realizing the Kummer system for the multiplicative group
with one point and the unit marked. -/
def KummerFrames : Prop :=
  ∀ {k : Type} [Field k] (s : k →+* ℂ) (x : kˣ) (z : ℂ) (_ : Complex.exp z = s x),
    ∃ r : (cell (fun _ : Unit => x)).Frames s 1 (Fin 2), r.hsys.dual = MixedTate.kummer z

end OAI.NumberTheory.Transcendence.MumfordTate.Example

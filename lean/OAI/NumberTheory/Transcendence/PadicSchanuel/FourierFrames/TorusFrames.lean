module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.FrameConstruction
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.SheetLogarithms

/-!
# Analytic branches of torus Fourier frames

Logarithms of torus and sheet coordinates specify the endpoint roots used for analytic
continuation and for the corresponding transition matrix.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
open Polylogarithm Matrix

variable {s : Shape} (c : s.Code) (i : s.Q)

def analyticRoots (N : ℕ) (x : s.Q → ℂ) : EndpointRoots s c i N where
  r j := spin (x j / N)
  w j := spin (principalSheetLog (dot j.1.val x) j.2 / N)

variable {N : ℕ} [NeZero N]

lemma analyticRoots_good {x : s.Q → ℂ}
    (h : ∀ a ∈ s.active c i, ‖spin (dot a x)‖ < 1) :
    (analyticRoots c i N x).Good (spin (1 / N)) := by
  refine ⟨fun _ => spin_ne _, fun _ => spin_ne _, ?_⟩
  intro j
  unfold analyticRoots
  dsimp
  rw [spin_div_pow, spin_principalSheetLog (h j.1.val j.1.property), sheetFactor_dot]

variable {m : Type} [Fintype m] [DecidableEq m]

/-- Arch jet gate. -/
def torusTransport (D : ℕ) (p : GL s.Wire (ZMod N) →* Equiv.Perm m)
    (x y : s.Q → ℂ) : GL (Fin D × m) ℂ :=
  rootTransport D p (spin (1 / N)) (analyticRoots c i N x) (analyticRoots c i N y)

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

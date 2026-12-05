module

public import OAI.Yamabe.TorusCap.Chambers.Basic

namespace OAI

/-!
# The labels required for the two cap tests
-/

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Chambers
open Yamabe.Monopole

/-- Distinguished axial label in the degree-one calibration. -/
def active₂ : TorusAngles := ![1/4, 1/4, 1/4, 0]

/-- Axial label carrying the transported count at the final filling. -/
def active₃ : TorusAngles := ![1/6, 1/6, 1/6, 0]

/-- Auxiliary degree-two root labels needed as leaves of the transport protocol.
Simple-factor criterion excludes the entire active conjugacy class.
No conjugacy normalization; all listed logarithms are available. -/
def inactive₂ : Set TorusAngles :=
  {t | t ∈ grid ∧ (∃ i : Fin 3, t i.castSucc ≠ 1/4) ∧
    ∀ w : Weight, ∃ n : ℤ, 2 * w.eval t = n + (1/2 : ℝ)}

def labels₂ : Set TorusAngles := insert active₂ inactive₂

/-- 24 conjugacy representatives of axial labels in the final filling. -/
def labels₃ : Set TorusAngles :=
  {t | (∀ i : Fin 3, t i.castSucc = 1/6 ∨ t i.castSucc = 1/2) ∧
    (t 3 = -1/3 ∨ t 3 = 0 ∨ t 3 = 1/3)}

end Yamabe.TorusCap.Chambers

end

end

end OAI

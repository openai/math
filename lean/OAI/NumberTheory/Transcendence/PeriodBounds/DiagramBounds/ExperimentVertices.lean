module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Step
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.AuxiliaryStabilization

/-! Layout and vertices for one K3.6 experiment
(one gate; no appeal to the preparation compiler).

The arithmetic operator is called a `Mov` at this level.
Calibration can additionally identify its action with
the wire-action of a gate (which can also be run on AuxiliaryCompletion vertices).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Presentation

variable [OperatorBounds] (F : ThermalInput) (n : ℕ)
  (X L H : Type)
  [Finite X] [Nonempty X] [Finite L] [Nonempty L] [Finite H] [Nonempty H]
  (M : Safe F.C.mood)

namespace TorchScene

abbrev screen := (F.page n X ◇ F.page n X) ◇ M
abbrev Action := Mov (screen F n X M) (screen F n X M)

variable {X L H}

def o : Hall F.C (screen F n X M) :=
  (hallO F.C (F.page n X) ⊠ hallO F.C (F.page n X)) ⊠ hallO F.C M

variable (e : X ≃ L × H) (u v : ℝ)

def edge : Hall F.C (screen F n X M) :=
  (hallO F.C (F.page n X) ⊠ F.stepRead n e u v) ⊠ hallO F.C M

variable {M} (g : Action F n X M)

def moved : Hall F.C (screen F n X M) :=
  g.act F.C (edge F n M e u v)

def recoup (t : unitInterval) : Hall F.C (screen F n X M) :=
  chord (moved F n e u v g) (edge F n M e (u/t) (v/t)) t

/-- Unscaled-diagonal. -/
def diagonal : ℝ :=
  dist (edge F n M e u v) (moved F n e u v g)

/-- The leg length (without mode register). -/
def amp : ℝ := dist (hallO F.C (F.page n X)) (F.stepRead n e u v)

@[simp] theorem dist_oe (M : Safe F.C.mood) :
    dist (o F n M) (edge F n M e u v) = amp F n e u v := by
  rw [o, edge, dist_pack_right, dist_pack_left, amp]

variable (M)
variable [Stabilize.{1,1}] {S : Mask (Safe F.C.mood)}
  (x : AuxiliaryCompletion F.C S (F.page n X))

def peak : AuxiliaryCompletion F.C S (screen F n X M) :=
  (x ⊠ AuxiliaryCompletion.put S (F.stepRead n e u v)) ⊠ AuxiliaryCompletion.o F.C S M

@[simp] theorem dist_peak_edge :
    dist (peak F n M e u v x) (AuxiliaryCompletion.put S (edge F n M e u v)) =
      dist x (AuxiliaryCompletion.o F.C S (F.page n X)) := by
  rw [edge, peak, AuxiliaryCompletion.put_pack, AuxiliaryCompletion.put_pack, AuxiliaryCompletion.put_hallO, AuxiliaryCompletion.put_hallO,
    dist_pack_right, dist_pack_right]

def fee (g : Action F n X M) (t : unitInterval) : ℝ :=
  dist (peak F n M e u v x) (AuxiliaryCompletion.put S (recoup F n e u v g t))

end TorchScene
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

module

public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.PrismLamp
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-!
# Lamp prism of a solar map of local metric systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Solar

open Geometry.Langlands

variable {C : Ac} [Tensor C] [Rows C] {s t : Bool} {T : LMS C t}

theorem isSolar {S : LMS C s} (R : S.Solar T) (A : Row C) :
    IsSolar 0 0 (R.toFun (A := A)) where
  norm x := by rw [← dist_eq_d₂, ← dist_eq_d₂, R.dist_zero]
  map_shift := R.map_shift
  monotone := R.monotone A

variable {S : LMS C} (R : S.Solar T) {A : Row C}
  [LampOK (S A)] [Scannable (S A)]

variable (A) in
/-- The lamp prism. Apply e.g. under `[S.Cone] [RecognitionAPI.{u}]`. -/
def prism : Prism (Lamp (S A)) (0 : T A) := (R.isSolar A).prism

lemma prism_sends (x : S A) :
    (R.prism A).Sends (scanLamp (S A) x) (R x) := by
  exact (R.isSolar A).prism_sends x

end OAI.NumberTheory.Langlands.LMS.Solar

module

public import OAI.NumberTheory.Transcendence.Schanuel.Swap.Band
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits

/-!
# Splitting binary digits at a threshold
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

open Calibration

variable (p : Plan) (b s : ℕ → ℕ) (α : Type) [Fintype α] [DecidableEq α]

def busLamp : Lamp (bandRack (fun n => ComplexDigits (b n) α)) :=
  bandLamp p _ (fun n => ComplexDigits (min (s n) (b n)) α) (fun n => ComplexDigits (b n - s n) α)
    (fun n => (ComplexDigits.chart _ _ (by omega) α).symm)

lemma busLamp_valid (h : p.Sized (bandRack (fun n => ComplexDigits (b n) α))) :
    (busLamp p b s α).Valid p :=
  bandLamp_valid _ _ _ _ _ h

lemma busLamp_dist_sq (n : ℕ) (E : ThermalSystem (p.sky n)) :
    dist ((busLamp p b s α).on p n E) (StateLimit.cold E _) ^ 2 * Real.log (p.K n) =
      width (ComplexDigits (b n - s n) α) :=
  bandLamp_dist_sq ..

end OAI.NumberTheory.Transcendence.Schanuel.Swap

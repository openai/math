module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.Ringing.LoopWalk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Threshold
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Threshold.ThresholdWalk
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Paste
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Gate.GateScan

/-!
Acceleration as seen through an entry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Emission _root_.CategoryTheory Filter

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Script}
variable {I : Type} {U : UFrame I}
variable {D : Depot K}
variable {y : Year K S} {p : y.Buttons} {s : ℕ → ℕ} {A : S.Request} {c F : Face}
variable {i j : (S.theme I).Pad U}

namespace Emission.Loop
open Lab

lemma enter [Theme.GrowLaw] [Price.InitialAPI] (l : D.Law)
    (ci : U.CI) {g}
    (single : D.Threshold (years y I) (U := U) ⊤ (buttons p I) s (patch A I) c g F)
    (double : D.Threshold (years y _) (U := two U) ⊤ (buttons p _) s (patch A _) c g F)
    (hi : Fits A g F i)
    (win : Window U (fun _ => D.hub (years y I) g i) (orth c) (c.route g)) :
    Slab U (fun _ => D.hub (years y I) c i) (fun _ => D.hub (years y I) g i)
      (D.enter U (years y I) c g i.data)
      (D.accel y A c F i) (D.accel y A g F i)
      (fun _ => D.enter U (years y I) c g i.data) := by
  have h : Ringing U y p s A g F := ⟨ci,single.large,double.large⟩
  have here := single.gate_fits hi
  have there := double.gate_fits (h.slow_fits hi)
  have last := double.gate_fits (h.fast_fits hi)
  exact ((last.scan (π := .id _) l ci Function.bijective_id win (.of_forall fun _ => here)).pre
    ⟨(double.walk l.toBasicLaw (h.slow_fits hi) (h.fast_fits hi) (cross hi hi)).symm⟩).pre
      (l.replay.enter (f := slow U) here there)

end Emission.Loop

end OAI.NumberTheory.Langlands.LatticeModifications

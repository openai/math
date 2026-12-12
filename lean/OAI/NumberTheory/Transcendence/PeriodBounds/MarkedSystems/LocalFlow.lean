module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleChart
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import Mathlib.Analysis.Analytic.Basic

/-!
# Local motion in an étale chart

Syntax only; the flow property is for separate proof.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Sheet

variable {H : Hall}

@[expose] public section

open Filter _root_.Topology

/-- A flow near the anchor. Holomorphy property stated on plots. -/
def IsFlow (S : Option (Sheet H.A)) (f : H.Mark → ℂ → H.Mark) : Prop :=
  (∀ x, f x 0 = x) ∧
  ∀ᶠ a : H.Mark × ℂ in 𝓝 (H.zero, 0),
    ContinuousAt (Function.uncurry f) a ∧
    Moves S (H.loc a.1).toRingHom (H.loc (f a.1 a.2)).toRingHom a.2 ∧
    ∀ (x : ℂ → H.Mark) (z : ℂ → ℂ) (t : ℂ),
      x t = a.1 → z t = a.2 → ContinuousAt x t →
      (∀ r, AnalyticAt ℂ (fun u => H.loc (x u) r) t) →
      AnalyticAt ℂ z t →
      ∀ r, AnalyticAt ℂ (fun u => H.loc (f (x u) (z u)) r) t

def flow (S : Option (Sheet H.A)) : H.Mark → ℂ → H.Mark :=
  match S with
  | none => fun x _ => x
  | some T =>
    letI : Nonempty H.Mark := ⟨H.zero⟩
    Classical.epsilon (IsFlow (some T))

end

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Sheet

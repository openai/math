module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleChart
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic

/-! Analytic motion on a sheet. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Sheet

open Filter Topology

variable {A : Type} [CommRing A] {T : Type} [TopologicalSpace T]

def Walk (S : Option (Sheet A)) (loc : T → A →+* ℂ) (t : T) (f : T → ℂ → T) : Prop :=
  (∀ x, f x 0 = x) ∧
  ∀ᶠ a : T × ℂ in 𝓝 (t, 0),
    ContinuousAt (Function.uncurry f) a ∧
    Moves S (loc a.1) (loc (f a.1 a.2)) a.2 ∧
    ∀ (x : ℂ → T) (z : ℂ → ℂ) (u : ℂ),
      x u = a.1 → z u = a.2 → ContinuousAt x u →
      (∀ r, AnalyticAt ℂ (fun w => loc (x w) r) u) →
      AnalyticAt ℂ z u →
      ∀ r, AnalyticAt ℂ (fun w => loc (f (x w) (z w)) r) u

theorem walk_none (loc : T → A →+* ℂ) (t : T) :
    Walk none loc t (fun x _ => x) :=
  ⟨fun _ => rfl, .of_forall fun _ => ⟨continuous_fst.continuousAt, rfl,
    fun _ _ _ _ _ _ h _ => h⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Sheet

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff

/-!
# Finite comparator and shift with monodromy

Corollaries useful for *Arithmetic estimates* §E.9. Slicing uses the case of comparison
with a constant anchor field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Topology
open scoped unitInterval

namespace Arena

variable [Digit] {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}

structure Buttons (A : Arena) (Ω : Expo p) (X : Type) [Alphabet X]
    (r : deck p →* Equiv.Perm X) : Prop where
  shift {f : T → A X} (hf : A.Hosts Ω r f) (s : ℝ) :
    A.Hosts Ω r (fun x => A.shift (f x) s) ∧
    A.total Ω (fun x => A.shift (f x) s) = A.total Ω f
  anchor (s : ℝ) :
    A.Hosts Ω r (fun _ => A.anchor X s) ∧ A.total Ω (fun _ => A.anchor X s) = 0
  comparison [AddCommGroup X] (hr : ∀ γ x y, r γ (x+y) = r γ x + r γ y)
      {f g : T → A X} (hf : A.Hosts Ω r f) (hg : A.Hosts Ω r g) :
    A.Hosts Ω r (fun x => lowOut (f x) (g x)) ∧
    A.Hosts Ω r (fun x => highOut (f x) (g x)) ∧
    A.total Ω (fun x => lowOut (f x) (g x)) + A.total Ω (fun x => highOut (f x) (g x))
      ≤ A.total Ω f + A.total Ω g

end Arena

class FiniteShiftCosts : Prop where
  buttons [Digit] (A : Arena) [A.Spry]
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
      (Ω : Expo p) {X : Type} [Alphabet X] (r : deck p →* Equiv.Perm X) :
    A.Buttons Ω X r

end OAI.NumberTheory.Transcendence.PeriodBounds

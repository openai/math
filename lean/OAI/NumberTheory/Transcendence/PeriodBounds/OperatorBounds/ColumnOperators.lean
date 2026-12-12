module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Presentations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuedPresentations

/-!
# Mapping presentations by column operators

Using the mild budget of the ambient spaces.
Adapted from Schanuel.Presentation.Representative and PadicSchanuel.Lattices.ValuedPresentations.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Filter

/-- Expense certificate (budget for TP and for scaled log norm). -/
@[implicit_reducible]
def ValuationType.Low (f : ValuationType) (t : ℝ) (m n : PortLayout) : Matrix n.port m.port ℂ → ℝ → Prop :=
  match f with
  | .arch => Cost t m n
  | @ValuationType.frost _ _ => ValuedColumnCost t m n

namespace ValuationType.Low
open OAI.NumberTheory.Transcendence.Schanuel Tensor

variable {f : ValuationType} {t : ℝ} {m n : PortLayout} {E : Matrix n.port m.port ℂ} {a : ℝ}

lemma nonneg (h : f.Low t m n E a) : 0 ≤ a := by cases f <;> exact h.1

lemma tp (h : f.Low t m n E a) :
    TP ((n.net.map wall).prod (m.net.map wall)) (ThermalPrice.vec E) a := by cases f <;> exact h.2

lemma op (h : f.Low t m n E a) : f.On E (Real.exp (a / t)) := by cases f <;> exact h.3

lemma intro (ha : 0 ≤ a)
    (ht : TP ((n.net.map wall).prod (m.net.map wall)) (ThermalPrice.vec E) a)
    (ho : f.On E (Real.exp (a / t))) : f.Low t m n E a := by cases f <;> exact ⟨ha,ht,ho⟩

end ValuationType.Low

namespace Scroll
variable {ι : Type} {m : ValuedScale ι} {d e : Bulk ι} {X Y : Frame ι}

/-- Literal arrow: can map solutions by inexpensive column operators
for almost all parameters. -/
@[implicit_reducible]
def Lit (p : Scroll m d X) (q : Scroll m e Y) (M : Mats Y X) : Prop :=
  ∃ a : ι → ℝ, m.Mild (fun i => a i / m.eps i) ∧ ∀ᶠ i in m.U, ∃ E,
    m.fire.Low (m.t i) (p.pp i).portLayout (q.pp i).portLayout E (a i) ∧
    (p.pp i).Action (q.pp i) (M i) E

lemma lit_zero_budget {p : Scroll m d X} {q : Scroll m e Y} {M : Mats Y X}
    (h : ∀ᶠ i in m.U, ∃ E, m.fire.Low (m.t i) (p.pp i).portLayout (q.pp i).portLayout E 0 ∧
      (p.pp i).Action (q.pp i) (M i) E) :
    p.Lit q M := ⟨fun _ => 0, by simpa using m.mild_const 0, h⟩

end Scroll
end OAI.NumberTheory.Transcendence.PeriodBounds

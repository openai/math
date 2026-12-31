module

public import Mathlib.Analysis.Normed.Group.Ultra
public import OAI.NumberTheory.Langlands.Tower.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Towers with a dense cover admitting roots
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tower

open Polynomial

structure Cover {C : Type} [NormedField C] {S : Set C} (T : Tower C S) where
  B : Type
  [ring : CommRing B]
  root (p : B[X]) : p.Monic → 0 < p.degree → ∃ b, p.eval b = 0
  eval : T.X → B →+* C
  coord : ∃ b, IsUnit b ∧ ∀ x, eval x b = T.proj x
  mem (b) : (fun x => eval x b) ∈ T.R
  dense {f} : f ∈ T.R → ∀ ε : ℝ, 0 < ε → ∃ b, ∀ x, ‖f x - eval x b‖ ≤ ε

attribute [instance] Cover.ring

def FreeTheorem : Prop :=
  ∀ {C : Type} [NormedField C] [CharZero C] [IsAlgClosed C] [IsUltrametricDist C]
    {S : Set C}, IsClosed S → ∀ {r R : ℝ}, 0 < r → (∀ x ∈ S, r ≤ ‖x‖ ∧ ‖x‖ ≤ R) →
      ∃ T : Tower C S, Nonempty T.Cover

end OAI.NumberTheory.Langlands.Tower

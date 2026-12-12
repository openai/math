module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Presentation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ConnectionProperties

/-!
# Regular singularity — signature

Closure of geometric panels under tensor, sum, subquotient,
and also dual. A claim that such panels are regular singular,
even when this presentation is only available locally algebraically.

Uses and adapts this project throughout, notably the prior OAI.Analysis.MatrixConnection.connection
specification and the panel presentation grammar.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open OAI.NumberTheory.Transcendence.IteratedPeriods

variable {p : ℕ} [Fact p.Prime] {H J : Hall}

namespace Panel

-- Port of Presented grammar from Presentation, adding dual
inductive DigitRing : {n : Type} → [DecidableEq n] → [Fintype n] → Panel p H n → Prop where
  | geo {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n} :
      X.Geo → DigitRing X
  | tate (i : ℤ) : DigitRing (Panel.tate p H i)
  | tensor {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Panel p H m} :
      DigitRing X → DigitRing Y → DigitRing (X.tensor Y)
  | sum {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Panel p H m} :
      DigitRing X → DigitRing Y → DigitRing (X.sum Y)
  | mono {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Panel p H m}
      (f : X.Map Y) : f.Mono → DigitRing Y → DigitRing X
  | epi {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Panel p H m}
      (f : X.Map Y) : f.Epi → DigitRing X → DigitRing Y
  | dual {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n} :
      DigitRing X → DigitRing X.dual

variable {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}

-- Ported/adapted from Presentation
lemma Presented.spool (h : X.Presented) : X.DigitRing := by
  induction h with
  | geo h => exact .geo h
  | tate i => exact .tate i
  | tensor _ _ h k => exact .tensor h k
  | sum _ _ h k => exact .sum h k
  | mono f g _ h => exact .mono f g h
  | epi f g _ h => exact .epi f g h

lemma DigitRing.pull [MarkedBaseChange] (h : X.DigitRing) (f : Pass J H) : (X.pull f).DigitRing := by
  induction h with
  | geo h => exact .geo (h.pull f)
  | tate i =>
      simp only [Panel.tate, pull_powers]
      exact .tate i
  | tensor _ _ h k => rw [pull_tensor]; exact .tensor h k
  | sum _ _ h k => rw [pull_sum]; exact .sum h k
  | mono g hg _ h => exact .mono (g.pull f) hg h
  | epi g hg _ h => exact .epi (g.pull f) hg h
  | dual _ h => rw [pull_dual]; exact .dual h

lemma DigitRing.sound [HodgeEstimate] [HorizontalClosure] (h : X.DigitRing) : X.Sound := by
  induction h with
  | geo h => exact HodgeEstimate.sound (.geo h)
  | tate i => exact HodgeEstimate.sound (.tate i)
  | tensor _ _ h k => exact h.tensor k
  | sum _ _ h k => exact h.sum k
  | mono f g _ h => exact .mono f g h
  | epi f g _ h => exact .epi f g h
  | dual _ h => exact h.dual

def RegularSingularCover (X : Panel p H n) : Prop :=
  ∀ (k : Type) [Field k] (a : H.A →+* k),
    ∃ (J : Hall) (f : Pass J H) (b : J.A →+* k), b.comp f.ψ = a ∧ (X.pull f).DigitRing

lemma DigitRing.cover (h : X.DigitRing) : X.RegularSingularCover :=
  fun _ _ a => ⟨_, .id _, a, rfl, by simpa using h⟩

end Panel

class Splice : Prop where
  rs : ∀ {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {X : Panel p H n}, X.RegularSingularCover → ∀ {ω}, X.Fits ω → HasRegularSingularities ℚ H.A ω

namespace Panel

variable [Splice] {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}

lemma DigitRing.rs (h : X.DigitRing) {ω} : X.Fits ω → HasRegularSingularities ℚ H.A ω := Splice.rs h.cover

lemma Presented.rs (h : X.Presented) {ω} : X.Fits ω → HasRegularSingularities ℚ H.A ω := h.spool.rs

end Panel
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

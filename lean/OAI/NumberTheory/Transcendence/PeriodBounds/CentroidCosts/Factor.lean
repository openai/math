module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.BasisChange
import Mathlib.Data.Fintype.EquivFin

/-!
# Bounded factorization

Data for decomposing any bounded twist (`Mov`) as a gate (`AdmissibleGate`) times a scalar.
Companion lemma `Mov.factor_spec` assumes `[DisplacementTheory]` (`[OperatorBounds]` will suffice).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Mov

open Filter Topology

variable {ι : Type} {m : ValuedScale ι} {X Y : Safe m}

def IsFactor (g : Mov X Y) (s : ℝ) (h : AdmissibleGate X Y) : Prop :=
  ∃ c : ι → ℂ, (∀ i, c i ≠ 0 ∧ c i ∈ m.K ∧ g.mat i = c i • h.mat i)
    ∧ Tendsto (fun i => m.t i * Real.log (m.v (c i))) m.U (𝓝 s)

open Classical in
noncomputable def factor (g : Mov X Y) : ℝ × AdmissibleGate X Y :=
  if e : ∃ s h, g.IsFactor s h then
    (e.choose, e.choose_spec.choose)
  else
    (0, AdmissibleGate.perm fun i => Fintype.equivOfCardEq (g.card_eq i))

end OAI.NumberTheory.Transcendence.PeriodBounds.Mov

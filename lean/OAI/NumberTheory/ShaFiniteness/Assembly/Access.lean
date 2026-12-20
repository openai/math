module

public import OAI.NumberTheory.ShaFiniteness.Activation.Account
public import OAI.NumberTheory.ShaFiniteness.Assembly.Trial
public import OAI.NumberTheory.ShaFiniteness.Ops.Theory
public import OAI.NumberTheory.ShaFiniteness.Switches

/-!
# Readiness for requested models
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly

open OAI.NumberTheory.RankCircuits EC Filter

variable {E : Geo} {u : Param}

section
variable [TapeTheory] [FlagTheory.{1}]
  {a : ActData E u} (ac : Account a) (S : Model a.script)

lemma bill_budget (q : ℚ) :
    ac.bill q (S.budget targetMenu) = ac.bill q S.fee :=
  ac.congr (fun _ hb => S.budget_valid hb)

variable [PriceTheory]

abbrev here := S.site a.arena.unram targetMenu

lemma bill_here (q : ℚ) :
    ac.bill q (here S).budget = ac.bill q S.fee := bill_budget ac S q

end

class Access [TapeTheory] [FlagTheory.{1}] [PriceTheory] : Prop where
  activate (E : Geo) : ∀ᶠ u in large, ∀ a : ActData E u,
    ∃ ac : Account a, ∀ S : Model a.script, targetMenu ≤ S.menu → TensorModel (here S) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q → Ready (here S) q ac.bill

end Assembly
end OAI.NumberTheory.ShaFiniteness

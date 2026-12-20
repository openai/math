module

public import OAI.NumberTheory.ShaAV.SF.Activation.Account
public import OAI.NumberTheory.ShaAV.SF.Assembly.Trial
public import OAI.NumberTheory.ShaFiniteness.Ops.Theory
public import OAI.NumberTheory.ShaAV.SF.Switches
public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit

/- Modified from ShaFiniteness.Assembly.Access; see also credits in ShaFiniteness. -/

/-!
# Readiness for requested models
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly

open OAI.NumberTheory.RankCircuits EC

variable {u : ParamV}

section
variable [TapeTheory] [FlagTheory.{1}]
  {a : ActDataV u} (ac : AccountV a) (S : Model a.script)

variable [PriceTheory]

abbrev hereV := S.site a.arena.unram targetMenu

lemma bill_hereV (q : ℚ) :
    ac.bill q (hereV S).budget = ac.bill q S.fee :=
  ac.congr (fun _ hb => S.budget_valid hb)

end

/-- For given arithmetic data and matrix kit, choose an account making
any tensor model ready for prepared offsets (see `ReadyV`). -/
class AccessV [TapeTheory] [FlagTheory.{1}] [PriceTheory] : Prop where
  activate {u : ParamV} (a : ActDataV u) (kit : Jets.MatrixKitV a) :
    ∃ ac : AccountV a, ∀ S : Model a.script, targetMenu ≤ S.menu → TensorModel (hereV S) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q → ReadyV (hereV S) q ac.bill

end Assembly
end OAI.NumberTheory.ShaFiniteness

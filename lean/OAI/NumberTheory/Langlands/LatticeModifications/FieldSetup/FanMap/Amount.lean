module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Quorum amount of framed fan coins
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap

open Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveLocale] (s : S.FanMap) {p : Nat.Primes} (l : S.Scope p)

lemma trace_coin :
    l.trace Unit (LocallyConstant.charFn ℝ (s.clopen_coin l)) = s.mass := by
  let := (l.setting Unit).action
  rw [← s.coin_mass l]
  apply l.trace_amount Unit _ (s.large_panel l)
  intro d
  rw [← s.diagram_preimage_coin l, LocallyConstant.coe_charFn]
  rfl

lemma trace_represents {U : Set (l.setting Unit).Stone} (hu : IsClopen U)
    (h : s.Represents l U) :
    l.trace Unit (LocallyConstant.charFn ℝ hu) = s.mass := by
  obtain rfl := s.ext_coin l hu h
  exact s.trace_coin l

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap

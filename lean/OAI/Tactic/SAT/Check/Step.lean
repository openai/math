module

public import OAI.Tactic.SAT.Check.Derivation
public import OAI.Tactic.SAT.Check.Bundle

/-! # Proof steps -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

inductive Rule where
  | derive (w : Witness)
  | copy
  | taut

def Step (c : Config) (sources targets : Bundle) : Prop :=
  ∀ k M, sources.Claim c k M → targets.Claim c k M

def checkStep (c : Config) (sources targets : Bundle)
    (filter? : Option Nat) (rule : Rule) : Bool :=
  let s := (sources.db c).filter filter?
  let t := targets.db c
  c.check && targets.checkShape &&
  match rule with
  | .derive w => Engine.check ⟨c, t.cat s, t.size, w⟩
  | .copy => t.checkCopy s
  | .taut => t.checkTaut

theorem checkStep_sound (c : Config) (sources targets : Bundle)
    (filter? : Option Nat) (rule : Rule)
    (h : checkStep c sources targets filter? rule = true) :
    Step c sources targets := by
  simp only [checkStep, Bool.and_eq_true] at h
  obtain ⟨⟨hc, ht⟩, h⟩ := h
  intro k M src
  obtain ⟨hs₀, vs₀⟩ := Bundle.of_claim src
  obtain ⟨hs, vs⟩ := DB.filter_sound hs₀ vs₀ filter?
  rw [Bundle.claim_iff ht]
  have ht := Bundle.shape c ht
  have hc := Config.of_check hc
  cases rule with
  | derive w =>
    let s := (sources.db c).filter filter?
    let t := targets.db c
    have hv := Engine.sound ⟨c, t.cat s, t.size, w⟩ hc
      (DB.shape_cat ht hs) (Nat.le_add_right _ _) h (DB.validFrom_cat ht hs vs)
    exact ((DB.valid_cat ht hs).mp hv).1
  | copy => exact DB.copy_sound h vs
  | taut => exact DB.taut_sound hc ht h

end OAI.Tactic.SAT.Check

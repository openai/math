module

public import OAI.NumberTheory.Langlands.URep.Class.TimeGroupTimeMult
public import OAI.NumberTheory.Langlands.ModeIrred
public import OAI.NumberTheory.Langlands.UOpsDual
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsInduction
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.FRep.Basic

/-!
# Pure time multiplicity

`X.timeMult t` counts occurrences of the character `exp(i t x)`, i.e.
of the pure left mode `(1, -t)`. This is the pole multiplicity in field
spectral identities. Also here: multiplicity and induction principles
for general time modes.
-/

public section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K]

namespace TimeMode

lemma irred_homDim (m : TimeMode K) (X : URep.Class (TimeGroup K)) :
    m.rep.homDim X.rep = X.mult m.irred :=
  (m.irred_iso.symm.trans m.irred.val.rep_iso).homDim X.rep_iso

lemma irred_time (t : ℝ) :
    irred ((1, -t) : TimeMode K) =
      UDual.line ((timeChar t).comp (.fst _ _)) (fun _ => norm_timeChar _ _) := by
  apply UDual.char_injective
  funext z
  erw [irred_char, char_apply, UDual.char_line]
  change timeChar (- -t) _ * UDual.char (1 : UDual K) _ = timeChar t _
  rw [neg_neg, UDual.char_one, Pi.one_apply, mul_one]
  rfl

lemma dual_irred_eq (m : TimeMode K) :
    m.irred.dual = irred (m.1.dual, -m.2) := by
  apply UDual.char_injective
  funext z
  erw [UDual.char_dual, irred_char, char_apply, irred_char, char_apply,
    Prod.fst_inv, Prod.snd_inv, timeChar_inv, UDual.char_dual]

end TimeMode

namespace URep.Class

variable (X Y : Class (TimeGroup K))

lemma finite_modeHom_support :
    (Function.support fun m : TimeMode K => m.rep.homDim X.rep).Finite := by
  simp_rw [TimeMode.irred_homDim]
  exact X.finite_mult_support.preimage TimeMode.irred_injective.injOn

@[elab_as_elim]
lemma mode_induction {P : Class (TimeGroup K) → Prop} (X : Class (TimeGroup K))
    (zero : P 0) (mode : ∀ m : TimeMode K, P m.irred.val)
    (add : ∀ X Y, P X → P Y → P (X+Y)) : P X := by
  induction X using Class.induction with
  | zero => exact zero
  | step u Y h =>
    obtain ⟨m, rfl⟩ := TimeMode.irred_surjective u
    exact add _ _ (mode m) h

lemma timeMult_eq (t : ℝ) :
    X.timeMult t = X.mult (TimeMode.irred (1, -t)) := by
  rw [TimeMode.irred_time]
  let χ := (timeChar t).comp (.fst _ K)
  have h : ∀ z, ‖χ z‖ = 1 := fun z => norm_timeChar t z.1
  exact ((UDual.rep_line χ h).symm.trans (UDual.line χ h).val.rep_iso).homDim X.rep_iso

@[simp] lemma timeMult_zero (t : ℝ) : (0 : Class (TimeGroup K)).timeMult t = 0 := by
  rw [timeMult_eq, mult_zero]

@[simp] lemma timeMult_add (t : ℝ) :
    (X + Y).timeMult t = X.timeMult t + Y.timeMult t := by
  simp only [timeMult_eq, mult_add]

@[simp] lemma timeMult_dual (t : ℝ) :
    X.dual.timeMult t = X.timeMult (-t) := by
  rw [timeMult_eq, timeMult_eq, mult, mult, ← homDim_dual _ X]
  congr 1
  erw [← UDual.val_dual, TimeMode.dual_irred_eq]
  simp

set_option backward.isDefEq.respectTransparency.types false in
open scoped Classical in
lemma timeMult_irred (m : TimeMode K) (t : ℝ) :
    m.irred.val.timeMult t =
      if m.1 = 1 ∧ t = -m.2 then 1 else 0 := by
  rw [timeMult_eq, mult_val]
  have : m = (1, -t) ↔ m.1 = 1 ∧ t = -m.2 :=
    Prod.ext_iff.trans (and_congr_right' (show m.2 = -t ↔ _ by constructor <;> intro h <;> simp [h]))
  simp only [TimeMode.irred_inj, this]


lemma finite_timeMult_support : (Function.support X.timeMult).Finite := by
  have hi : Function.Injective (fun t => TimeMode.irred ((1, -t) : TimeMode K)) :=
    TimeMode.irred_injective.comp (fun _ _ h => neg_injective (congrArg Prod.snd h))
  rw [show X.timeMult = _ from funext (timeMult_eq X)]
  exact X.finite_mult_support.preimage hi.injOn

lemma sum_timeMult_le (s : Finset ℝ) :
    ∑ t ∈ s, X.timeMult t ≤ X.dim := by
  classical
  induction X using mode_induction with
  | zero => simp
  | add X Y hx hy =>
    simp_rw [timeMult_add, Finset.sum_add_distrib, dim_add]
    exact add_le_add hx hy
  | mode m =>
    calc
      _ ≤ ∑ t ∈ s, if t = -m.2 then 1 else 0 := by
        apply Finset.sum_le_sum
        intro t _
        rw [timeMult_irred]
        split_ifs <;> simp_all
      _ ≤ 1 := by simp; split <;> simp
      _ ≤ _ := m.irred.val.dim_pos_of_simple m.irred.simple

end URep.Class
end OAI.NumberTheory.Langlands

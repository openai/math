module

public import OAI.NumberTheory.Langlands.Rat
public import OAI.NumberTheory.Langlands.PlacesRestrict

import OAI.NumberTheory.Langlands.PlacesRational

/-! Places of the bottom located field. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

local notation "K" => (⊥ : LField)

open _root_.NumberField

@[simp] theorem p_botPrime (p : Nat.Primes) : (botPrime p).p = p := by
  let := inhabitedFinPlace K
  exact Function.rightInverse_invFun FinPlace.p_surjective p

theorem botPrime_injective : Function.Injective botPrime :=
  Function.LeftInverse.injective p_botPrime

@[simp] theorem restrict_botPlace (v : Place ℚ) :
    (botPlace v).restrict (algebraMap ℚ K) = v := by
  cases v with
  | finite v =>
    apply congrArg Place.finite (FinPlace.p_injective _)
    rw [FinPlace.p_restrict, p_botPrime]
  | infinite v =>
    exact congrArg Place.infinite (Subsingleton.elim _ _)

theorem botPlace_injective : Function.Injective botPlace :=
  Function.LeftInverse.injective (g := fun v => Place.restrict v (algebraMap ℚ K)) restrict_botPlace

theorem injective_restrict_bot :
    Function.Injective (fun w : Place K => w.restrict (algebraMap ℚ K)) := by
  let e := LField.botEquiv
  have he : (algebraMap ℚ K).comp e.toRingHom = RingHom.id _ := by
    rw [show algebraMap ℚ K = e.symm.toRingHom from Subsingleton.elim ..]
    ext x
    exact e.symm_apply_apply x
  apply Function.LeftInverse.injective (g := fun w => w.restrict e.toRingHom)
  intro w
  dsimp only
  rw [← Place.restrict_comp, he, Place.restrict_id]

@[simp] theorem botPlace_restrict (v : Place K) :
    botPlace (v.restrict (algebraMap ℚ K)) = v :=
  injective_restrict_bot (restrict_botPlace _)

@[simp] theorem botPrime_p (v : FinPlace K) : botPrime v.p = v := by
  rw [← v.p_restrict (algebraMap ℚ K)]
  exact Place.finite.inj (botPlace_restrict (.finite v))

theorem restrict_incl_bot {F : LField} (w : Place F) :
    w.restrict (LField.incl bot_le) = botPlace (w.restrict (algebraMap ℚ F)) := by
  apply injective_restrict_bot
  dsimp only
  rw [← Place.restrict_comp, restrict_botPlace]
  congr 1
  exact Subsingleton.elim ..

theorem fin_restrict_incl_bot {F : LField} (w : FinPlace F) :
    w.restrict (LField.incl bot_le) = botPrime w.p := by
  rw [← w.p_restrict (LField.incl bot_le), botPrime_p]

end OAI.NumberTheory.Langlands

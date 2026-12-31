module

public import OAI.NumberTheory.Langlands.PlacesDefs
public import OAI.NumberTheory.Langlands.LField.Basic

/-!
# Places of the bottom located field
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open _root_.NumberField

lemma inhabitedFinPlace (F : Type) [Field F] [NumberField F] : Nonempty (FinPlace F) := by
  obtain ⟨P, hp⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨P, hp.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField F)⟩⟩

noncomputable section

/-- The finite place of the bottom located field at `p`. -/
def botPrime : Nat.Primes → FinPlace (⊥ : LField) :=
  letI := inhabitedFinPlace (⊥ : LField)
  Function.invFun FinPlace.p

/-- The place of the bottom located field at the given rational place. -/
def botPlace : Place ℚ → Place (⊥ : LField)
  | .finite v => .finite (botPrime v.p)
  | .infinite _ => .infinite (Classical.arbitrary _)

end

end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.Transcendence.Arith.Place.Below
public import OAI.NumberTheory.Transcendence.Arith.Galois
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Places over the bottom field

Identify its finite places with rational primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith


namespace FinPlace

variable {K : Type*} [Field K] [NumberField K]

lemma resPrime_surjective : Function.Surjective (resPrime (K := K)) := by
  intro p
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨v, hv⟩ := pPlaces_nonempty K p.val
  exact ⟨v, Subtype.ext (mem_pPlaces.mp hv)⟩

lemma resPrime_injective (h : Module.finrank ℚ K = 1) :
    Function.Injective (resPrime (K := K)) := by
  intro v w e
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have h' : (pPlaces K v.resPrime.val).card ≤ 1 :=
    (card_pPlaces_le _ _).trans h.le
  exact Finset.card_le_one.mp h' v (mem_pPlaces.mpr rfl) w (mem_pPlaces.mpr (by rw [e]))

lemma deg_one (v : FinPlace K) (h : Module.finrank ℚ K = 1) : v.deg = 1 :=
  Nat.le_antisymm (v.place.deg_le_finrank.trans h.le) v.deg_pos

lemma absNorm_of_rank_one (v : FinPlace K) (h : Module.finrank ℚ K = 1) :
    v.asIdeal.absNorm = v.resPrime.val := by
  rw [v.absNorm_eq, (mul_eq_one.mp (v.deg_one h)).2, pow_one]

end FinPlace

local notation "B" => (⊥ : IntermediateField ℚ ℂ)

lemma finrank_QBot : Module.finrank ℚ B = 1 := by simp

namespace FinPlace

def botEquiv : FinPlace B ≃ Nat.Primes :=
  Equiv.ofBijective resPrime ⟨resPrime_injective finrank_QBot, resPrime_surjective⟩

lemma botEquiv_apply (v : FinPlace B) : botEquiv v = v.resPrime := rfl

lemma absNorm_bot (v : FinPlace B) :
    v.asIdeal.absNorm = v.resPrime.val :=
  v.absNorm_of_rank_one finrank_QBot

end FinPlace

instance (p : ℕ) : Subsingleton (PPlace B p) :=
  ⟨fun v w => Subtype.ext (FinPlace.botEquiv.injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩

lemma pPlaces_bot (p : ℕ) [h : Fact p.Prime] :
    pPlaces B p = {FinPlace.botEquiv.symm ⟨p, h.out⟩} := by
  ext v
  rw [mem_pPlaces, Finset.mem_singleton]
  constructor
  · intro hv
    have he : FinPlace.botEquiv v = (⟨p, h.out⟩ : Nat.Primes) := Subtype.ext hv
    exact FinPlace.botEquiv.injective (he.trans
      (FinPlace.botEquiv.apply_symm_apply (⟨p, h.out⟩ : Nat.Primes)).symm)
  · intro hv
    have he := (congrArg FinPlace.botEquiv hv).trans (FinPlace.botEquiv.apply_symm_apply _)
    exact congrArg Subtype.val he

end OAI.NumberTheory.Transcendence.Arith

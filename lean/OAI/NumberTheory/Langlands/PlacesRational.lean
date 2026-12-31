module

public import OAI.NumberTheory.Langlands.PlacesCenter

/-!
# Places of the rationals
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

namespace FinPlace

theorem bijective_p : Function.Bijective (p (K := ℚ)) := by
  constructor
  · intro v w h
    have hc : (placesOver ℚ w.p).card ≤ 1 := by simpa using card_placesOver_le ℚ w.p
    exact Finset.card_le_one.mp hc v (by simpa using h) w (by simp)
  · intro p
    let : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨v, hv, _⟩ := exists_of_hom (algebraMap ℚ ℚ_[p.val]) p Padic.norm_p
    exact ⟨v, hv⟩

/-- Finite places of ℚ are primes. -/
@[expose] def ratEquiv : FinPlace ℚ ≃ Nat.Primes :=
  Equiv.ofBijective _ bijective_p

theorem p_injective : Function.Injective (p (K := ℚ)) := bijective_p.injective

@[simp] theorem ratEquiv_apply (v : FinPlace ℚ) : ratEquiv v = v.p := rfl

@[simp] theorem p_ratEquiv_symm (p : Nat.Primes) : (ratEquiv.symm p).p = p :=
  ratEquiv.apply_symm_apply p

lemma p_surjective : Function.Surjective (p (K := K)) := by
  intro p
  obtain ⟨v, hv⟩ := restrict_surjective (algebraMap ℚ K) (ratEquiv.symm p)
  dsimp only at hv
  exact ⟨v, by rw [← v.p_restrict (algebraMap ℚ K), hv, p_ratEquiv_symm]⟩

instance : Infinite (FinPlace K) :=
  Infinite.of_surjective p p_surjective

lemma restrict_rat (v : FinPlace K) :
    v.restrict (algebraMap ℚ K) = ratEquiv.symm v.p :=
  p_injective (by rw [p_restrict, p_ratEquiv_symm])

@[simp] lemma q_rat (v : FinPlace ℚ) : v.q = v.p.val :=
  le_antisymm (by simpa using v.q_le_pow) v.p_le_q

@[simp] lemma resDeg_rat (v : FinPlace ℚ) : v.resDeg = 1 := by
  apply (pow_right_strictMono₀ v.p.property.one_lt).injective
  dsimp only
  rw [pow_one, ← v.q_eq, v.q_rat]

open _root_.NumberField in
lemma asIdeal_rat (v : FinPlace ℚ) :
    v.asIdeal = Ideal.span {(v.p.val : 𝓞 ℚ)} := by
  obtain ⟨J, h⟩ := Ideal.dvd_span_singleton.mpr v.p_mem
  have he : Ideal.absNorm v.asIdeal = v.p.val := v.q_rat
  have hj : J = 1 := by
    rw [Ideal.one_eq_top]
    apply Ideal.absNorm_eq_one_iff.mp
    apply mul_left_cancel₀ v.p.property.ne_zero
    rw [mul_one, ← he, ← map_mul, ← h, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank, Module.finrank_self, pow_one, he]
  rw [h, hj, mul_one]

@[simp] lemma absRamIdx_rat (v : FinPlace ℚ) : v.absRamIdx = 1 := by
  rw [absRamIdx, ← asIdeal_rat, multiplicity_self
    (FiniteMultiplicity.of_not_isUnit (by simpa using v.isPrime.ne_top) v.ne_bot)]

end FinPlace

instance : Infinite (Place K) :=
  Infinite.of_injective Place.finite (fun _ _ => Place.finite.inj)

end OAI.NumberTheory.Langlands

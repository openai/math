module

public import OAI.NumberTheory.Langlands.MGL.Concrete
import OAI.NumberTheory.Langlands.MGL.Level
import OAI.NumberTheory.Langlands.LocalFieldBase
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Away levels
-/

open Topology

namespace OAI.NumberTheory.Langlands.MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- Even with the prime fixed the available away levels are cofinal.
Take any neighborhood (the topology on the away group being induced). -/
public theorem exists_awayK (p : Nat.Primes) {U : Set (MGL n (Adele F))}
    (h : U ∈ 𝓝 1) :
    ∃ b, 0 < b ∧ ¬ p.val ∣ b ∧ (awayK n F p (levelK n F b) : Set _) ⊆ U := by
  obtain ⟨m, hm, hmU⟩ := exists_levelK h
  obtain ⟨e, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p.val p.property.ne_one
  refine ⟨b, Nat.pos_of_ne_zero (right_ne_zero_of_mul hm.ne'), hb, fun g hg => hmU ?_⟩
  have h₁ := mem_levelK.mp hg.1
  have h₂ : primePart p g = 1 := hg.2
  refine mem_levelK.mpr ?_
  intro v
  cases v with
  | infinite v => exact h₁ _
  | finite v =>
    by_cases hv : v.p = p
    · have : eval v.toPlace g = 1 := congrFun h₂ ⟨v, hv⟩
      rw [this]
      exact Subgroup.one_mem _
    · have norm := norm_natCast_one_of_coprime v.Comp
        (v.norm_p.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.property.one_lt)))
        ((Nat.coprime_primes v.p.property p.property).mpr (mt Subtype.ext hv))
      rw [mem_levelAt, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm,
        one_pow, one_mul, ← mem_levelAt]
      exact h₁ _

end OAI.NumberTheory.Langlands.MGL

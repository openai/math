module

public import OAI.NumberTheory.Langlands.Place.Weight
import OAI.NumberTheory.Langlands.Place.ProductFormula

/-! Log product formula for the normalized places. -/
public section
open NumberField

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

namespace Place

open Langlands

lemma sum_weight_log_abv {x : K} (hx : x ≠ 0) (s : Finset (Place K))
    (hs : ∀ v ∉ s, v.abv x = 1) :
    ∑ v ∈ s, v.weight * Real.log (v.abv x) = 0 := by
  have h := product_formula_real hx
  simp only [coe_modulus, norm_algebraMap] at h
  rw [finprod_eq_prod_of_mulSupport_subset (s:=s)] at h
  · apply_fun Real.log at h
    rw [Real.log_prod (fun v _ => pow_ne_zero _ ((v.abv.pos_iff).mpr hx).ne'),Real.log_one] at h
    simp only [Real.log_pow] at h
    simp only [weight,div_mul_eq_mul_div, ← Finset.sum_div,h,zero_div]
  · intro v hv
    by_contra hn
    exact hv (by simp [hs v hn])

lemma sum_weight_log_split {x : K} (hx : x ≠ 0) (s : Finset (FinPlace K))
    (hs : ∀ v ∉ s, v.toPlace.abv x = 1) :
    (∑ v ∈ s, v.toPlace.weight * Real.log (v.toPlace.abv x)) +
    (∑ v : InfinitePlace K, v.toPlace.weight * Real.log (v x)) = 0 := by
  classical
  let fin : FinPlace K ↪ Place K := ⟨finite,fun _ _ => finite.inj⟩
  let inf : InfinitePlace K ↪ Place K := ⟨infinite,fun _ _ => infinite.inj⟩
  have hd : Disjoint (s.map fin) (Finset.univ.map inf) := by
    simp only [Finset.disjoint_left,Finset.mem_map]
    rintro _ ⟨_,_,rfl⟩ ⟨_,_,h⟩
    cases h
  let all := s.map fin ∪ Finset.univ.map inf
  have h := sum_weight_log_abv hx all (by
    rintro (v|v) hn
    · exact hs v fun h => hn (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v,h,rfl⟩))
    · exact (hn (Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩))).elim)
  unfold all at h
  rw [Finset.sum_union hd,Finset.sum_map,Finset.sum_map] at h
  exact h

end Place

lemma FinPlace.abv_other_prime (v : FinPlace K) {p : Nat.Primes} (h : p ≠ v.p) :
    v.toPlace.abv p.val = 1 := by
  have hn : (p.val : 𝓞 K) ∉ v.asIdeal := by
    rw [v.natCast_mem]
    intro k
    exact h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.2 p.2).mp k).symm)
  simpa using le_antisymm (v.abv_int_le_one _)
    (not_lt.mp (mt (v.abv_int_lt_one_iff _).mp hn))

end OAI.NumberTheory.Langlands

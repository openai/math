module

public import OAI.RepresentationTheory.Langlands.SCusp.Step

/-!
# Valuation and leading symbol

`Foil t x a` is a bound and symbol at once. Real indices;
off-grid values necessarily have zero symbol.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

def Foil (t : ℝ) (x : K) (a : resField K) : Prop :=
  (‖x‖ < radius K t ∧ a = 0) ∨
  ∃ (i : ℤ) (u : integers K), t = i ∧ x = key K ^ i * u ∧ a = residue _ u

namespace Foil

variable {t s : ℝ} {x y : K} {a b : resField K}

lemma le (h : Foil t x a) : ‖x‖ ≤ radius K t := by
  rcases h with h | ⟨i,u,rfl,rfl,rfl⟩
  · exact h.1.le
  rw [radius_int,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (integers.norm_le_one u)

lemma less (h : ‖x‖ < radius K t) : Foil t x 0 := Or.inl ⟨h,rfl⟩

lemma zero_iff (h : Foil t x a) : a = 0 ↔ ‖x‖ < radius K t := by
  rcases h with h | ⟨i,u,rfl,rfl,rfl⟩
  · exact iff_of_true h.2 h.1
  rw [residue_eq_zero_iff,integers.mem_maximalIdeal,norm_mul,← radius_int,
    mul_lt_iff_lt_one_right (radius_pos K _)]

lemma grid (h : Foil t x a) (ha : a ≠ 0) : ∃ i : ℤ, t = i := by
  rcases h with h | ⟨i,u,rfl,rfl,rfl⟩
  · exact (ha h.2).elim
  · exact ⟨_,rfl⟩

lemma unique (h : Foil t x a) (k : Foil t x b) : a = b := by
  rcases h with ⟨h,rfl⟩ | h
  · exact (k.zero_iff.mpr h).symm
  rcases k with ⟨k,rfl⟩ | k
  · exact (zero_iff (Or.inr h)).mpr k
  obtain ⟨i,u,rfl,rfl,rfl⟩ := h
  obtain ⟨j,v,e,f,rfl⟩ := k
  obtain rfl : i = j := by exact_mod_cast e
  rw [show u = v from Subtype.ext (mul_left_cancel₀ (zpow_ne_zero _ (key_ne K)) f)]

lemma base (i : ℤ) (u : integers K) :
    Foil i (key K ^ i * u) (residue _ u) := Or.inr ⟨i,u,rfl,rfl,rfl⟩

lemma factor {i : ℤ} (h : ‖x‖ ≤ radius K i) :
    ∃ u : integers K, x = key K ^ i * u := by
  refine ⟨⟨x / key K ^ i, ?_⟩, (mul_div_cancel₀ _ (zpow_ne_zero _ (key_ne K))).symm⟩
  rw [mem_integers,norm_div, ← radius_int]
  exact (div_le_one (radius_pos K _)).mpr h

lemma exists_of_le (h : ‖x‖ ≤ radius K t) : ∃ a, Foil t x a := by
  rcases lt_or_eq_of_le h with h | e
  · exact ⟨_,less h⟩
  obtain ⟨i,hi⟩ := exists_radius (norm_pos_iff.mp (e.symm ▸ radius_pos K t))
  obtain rfl := (radius_anti K).injective (e.symm.trans hi)
  obtain ⟨u,rfl⟩ := factor h
  exact ⟨_,base ..⟩

lemma lift (i : ℤ) (a : resField K) : ∃ x : K, Foil i x a := by
  obtain ⟨u,rfl⟩ := residue_surjective a
  exact ⟨_,base i u⟩

lemma zero : Foil t (0 : K) 0 := less (by rw [norm_zero]; exact radius_pos ..)

lemma at_zero (u : integers K) : Foil 0 (u : K) (residue _ u) := by
  simpa using base 0 u

lemma one : Foil 0 (1 : K) 1 := by simpa using at_zero (1 : integers K)

lemma pow (i : ℤ) : Foil i (key K ^ i) 1 := by simpa using base i (1 : integers K)

lemma neg (h : Foil t x a) : Foil t (-x) (-a) := by
  rcases h with ⟨h,rfl⟩ | ⟨i,u,rfl,rfl,rfl⟩
  · rw [neg_zero]; exact less (by rwa [norm_neg])
  · simpa using base i (-u)

lemma add (h : Foil t x a) (k : Foil t y b) : Foil t (x+y) (a+b) := by
  by_cases he : ∃ i : ℤ, t = i
  · obtain ⟨i,rfl⟩ := he
    obtain ⟨u,rfl⟩ := factor h.le
    obtain ⟨v,rfl⟩ := factor k.le
    rw [h.unique (base ..), k.unique (base ..)]
    simpa [mul_add] using base i (u+v)
  · obtain rfl : a = 0 := by_contra fun ha => he (h.grid ha)
    obtain rfl : b = 0 := by_contra fun hb => he (k.grid hb)
    rw [add_zero]
    exact less ((IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h.zero_iff.mp rfl) (k.zero_iff.mp rfl)))

lemma sub (h : Foil t x a) (k : Foil t y b) : Foil t (x-y) (a-b) := by simpa [sub_eq_add_neg] using h.add k.neg

lemma mul (h : Foil t x a) (k : Foil s y b) : Foil (t+s) (x*y) (a*b) := by
  have hi := h.le
  rcases h with ⟨h,rfl⟩ | ⟨i,u,rfl,rfl,rfl⟩
  · rw [zero_mul]
    exact less (by
      rw [norm_mul,radius_add]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h k.le
        (norm_nonneg _) (radius_pos K _))
  rcases k with ⟨k,rfl⟩ | ⟨j,v,rfl,rfl,rfl⟩
  · rw [mul_zero]
    exact less (by
      rw [norm_mul,radius_add,mul_comm, mul_comm (radius K _)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos k hi (norm_nonneg _) (radius_pos K _))
  · convert base (i+j) (u*v) using 1
    · rw [Int.cast_add]
    · rw [zpow_add₀ (key_ne K), mul_mul_mul_comm]
      rfl
    · rw [map_mul]

lemma sum {I : Type*} (S : Finset I) {x : I → K} {a : I → resField K}
    (h : ∀ i ∈ S, Foil t (x i) (a i)) :
    Foil t (∑ i ∈ S, x i) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (K := K) (t := t))
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (by simp [hj]))

lemma prod {I : Type*} (S : Finset I) {x : I → K} {a : I → resField K} {t : I → ℝ}
    (h : ∀ i ∈ S, Foil (t i) (x i) (a i)) :
    Foil (∑ i ∈ S, t i) (∏ i ∈ S, x i) (∏ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (one (K := K))
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h _ (by simp [hj]))

lemma drop (h : Foil t x a) (hs : s < t) : Foil s x 0 :=
  less (lt_of_le_of_lt h.le (radius_anti K hs))

lemma zero_symbol : Foil t x 0 ↔ ‖x‖ < radius K t :=
  ⟨fun h => h.zero_iff.mp rfl, less⟩

lemma sharp (h : Foil t x a) (ha : a ≠ 0) : ‖x‖ = radius K t :=
  le_antisymm h.le <| le_of_not_gt (h.zero_iff.not.mp ha)

lemma ne (h : Foil t x a) (ha : a ≠ 0) : x ≠ 0 :=
  norm_pos_iff.mp (by rw [h.sharp ha]; exact radius_pos K _)

end Foil
end OAI.RepresentationTheory.Langlands.SCusp

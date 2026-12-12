module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-! # Exponents of monomials in SNC divisors -/

public section

open CategoryTheory
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X}
variable {ι : Type*} {D : ι → X.IdealSheafData} {a : ι → X.Os x}

lemma SNCAt.generator_regular (h : f.SNCAt x D) (i : ι) {b : X.Os x}
    (hb : (D i).stalk x = Ideal.span {b}) : b ∈ (X.Os x)⁰ :=
  (h.principal i).of_le_span hb.le

/-- A product of powers in other labels doesn't vanish on a given label. -/
lemma SNCAt.monomial_stratum (h : f.SNCAt x D)
    (ha : ∀ i, (D i).stalk x = Ideal.span {a i}) (n : ι → ℕ)
    {i : ι} (hi : x ∈ (D i).support) {s : Finset ι} (hs : i ∉ s) :
    (∏ j ∈ s, a j ^ n j) ∉ (D i).stalk x := by
  obtain ⟨y, rfl⟩ := (D i).range_subschemeι.ge hi
  rw [← ker_mapOs_subschemeι, RingHom.mem_ker, map_prod]
  refine nonZeroDivisors.ne_zero (prod_mem fun j hj => ?_)
  rw [map_pow]
  have h' := h.stratum_range
    (e := fun _ : Unit => i) (m := fun _ : Unit => j)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (fun _ _ e => hs (e ▸ hj)) (by simp [ker_subschemeι])
  exact pow_mem (h'.generator_regular () (by
    rw [stalk_comap, ha, Ideal.map_span, Set.image_singleton])) _

/-- Monomial divisibility is measured by exponents at all active labels. -/
lemma SNCAt.monomial_dvd [Fintype ι] (h : f.SNCAt x D)
    (ha : ∀ i, (D i).stalk x = Ideal.span {a i}) (n m : ι → ℕ) :
    (∏ i, a i ^ n i) ∣ (∏ i, a i ^ m i) ↔ ∀ i, x ∈ (D i).support → n i ≤ m i := by
  classical
  refine ⟨fun hd i hi => ?_, fun hm => Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => ?_)⟩
  · by_contra! hlt
    have hb : a i ^ (m i + 1) ∣ (∏ i, a i ^ m i) :=
      (pow_dvd_pow (a i) hlt).trans ((Finset.dvd_prod_of_mem (fun j => a j ^ n j)
        (Finset.mem_univ i)).trans hd)
    obtain ⟨c, hc⟩ := hb
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), pow_succ, mul_assoc] at hc
    rw [mul_cancel_left_mem_nonZeroDivisors
      (pow_mem (h.generator_regular i (ha i)) _)] at hc
    apply h.monomial_stratum ha m hi (Finset.notMem_erase _ _)
    rw [hc, ha]
    exact Ideal.mem_span_singleton'.mpr ⟨c, mul_comm _ _⟩
  · by_cases hi : x ∈ (D i).support
    · exact pow_dvd_pow _ (hm i hi)
    · rw [mem_support_iff_stalk_ne_top, ha, not_ne_iff, Ideal.span_singleton_eq_top] at hi
      exact (hi.pow _).dvd

end AlgebraicGeometry.Scheme.Hom

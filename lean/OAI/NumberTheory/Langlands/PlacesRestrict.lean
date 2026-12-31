module

public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import OAI.NumberTheory.Langlands.FinPlace.OverPrime
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.Analysis.AbsoluteValue.Equivalence

/-!
# Restriction of places
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain

namespace OAI.NumberTheory.Langlands
variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [NumberField M]

namespace Place

open Langlands

lemma isNontrivial (v : Place K) : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, by rintro rfl; norm_num at hx, hx.ne'⟩

private lemma not_equiv (v : FinPlace K) (w : InfinitePlace K) :
    ¬ v.toPlace.abv.IsEquiv w.toPlace.abv := by
  intro h
  have hx : w.toPlace.abv ((2 : ℕ) : K) ≤ 1 := h.le_one_iff.mp (by
    rw [← map_natCast (algebraMap (𝓞 K) K)]
    exact v.abv_int_le_one (2 : ℕ))
  rw [abv_infinite, w.map_natCast] at hx
  norm_num at hx

lemma eq_of_isEquiv {v w : Place K} (h : v.abv.IsEquiv w.abv) : v = w := by
  cases v <;> cases w
  case finite.finite v w =>
    apply congrArg
    apply HeightOneSpectrum.asIdeal_injective
    ext x
    rw [← v.abv_int_lt_one_iff, ← w.abv_int_lt_one_iff]
    exact h.lt_one_iff
  · exact (not_equiv _ _ h).elim
  · exact (not_equiv _ _ h.symm).elim
  · exact congrArg _ (InfinitePlace.eq_iff_isEquiv.mpr h)

lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  eq_of_isEquiv (fun x y => by rw [h, h])

end Place

namespace FinPlace

/-- An absolute value giving the right place on algebraic integers, with the right
normalization, must be our absolute value. -/
lemma abv_unique (v : FinPlace K) (a : AbsoluteValue K ℝ)
    (hint : ∀ x : 𝓞 K, a x < 1 ↔ x ∈ v.asIdeal)
    (hp : a v.p.val = (v.p.val : ℝ)⁻¹) : v.toPlace.abv = a := by
  have he : v.toPlace.abv.IsEquiv a := by
    apply AbsoluteValue.isEquiv_of_lt_one_imp v.toPlace.isNontrivial
    intro x hx
    obtain ⟨n, ⟨d, hd⟩, hn⟩ := v.exists_primeCompl_mul_eq_of_integer x
      ((v.abv_le_one_iff x).mp hx.le)
    change x * d = (n : K) at hn
    have hd' : 1 ≤ a d := le_of_not_gt ((hint d).not.mpr hd)
    refine (le_mul_of_one_le_right (a.nonneg x) hd').trans_lt ?_
    rw [← map_mul, hn, hint, ← v.abv_int_lt_one_iff, ← hn, map_mul]
    exact (mul_le_of_le_one_right (v.toPlace.abv.nonneg x) (v.abv_int_le_one d)).trans_lt hx
  obtain ⟨c, _, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp he
  have hv : 1 < (v.p.val : ℝ) := by exact_mod_cast v.p.property.one_lt
  have : c = 1 := by
    have h := congrFun hc (v.p.val : K)
    rw [v.abv_p, hp] at h
    exact (Real.rpow_right_inj (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hv).ne).mp
      (h.trans (Real.rpow_one _).symm)
  subst c
  ext x
  simpa only [Real.rpow_one] using congrFun hc x

/-- Restriction of a finite place. -/
def restrict (w : FinPlace L) (f : K →+* L) : FinPlace K :=
  letI := f.toAlgebra
  w.under (𝓞 K)

variable (w : FinPlace L) (f : K →+* L)

lemma mem_restrict (x : 𝓞 K) :
    x ∈ (w.restrict f).asIdeal ↔ RingOfIntegers.mapRingHom f x ∈ w.asIdeal := Iff.rfl

lemma restrict_algebraMap [Algebra K L] :
    w.restrict (algebraMap K L) = w.under (𝓞 K) := rfl

lemma p_restrict : (w.restrict f).p = w.p := by
  apply Nat.Primes.coe_nat_injective
  rw [← Nat.prime_dvd_prime_iff_eq (w.restrict f).p.property w.p.property, ← natCast_mem,
    mem_restrict, map_natCast]
  exact w.p_mem

lemma abv_restrict (x : K) :
    (w.restrict f).toPlace.abv x = w.toPlace.abv (f x) := by
  have e : (w.restrict f).toPlace.abv = w.toPlace.abv.comp f.injective := by
    apply abv_unique
    · intro z
      exact w.abv_int_lt_one_iff (RingOfIntegers.mapRingHom f z)
    · change w.toPlace.abv (f _) = _
      rw [map_natCast, p_restrict, w.abv_p]
  rw [e]
  rfl

lemma restrict_id : w.restrict (RingHom.id L) = w := rfl

lemma restrict_comp (z : FinPlace M) (g : L →+* M) (f : K →+* L) :
    z.restrict (g.comp f) = (z.restrict g).restrict f := rfl

lemma restrict_surjective : Function.Surjective (fun w : FinPlace L => w.restrict f) := by
  let := f.toAlgebra
  rintro ⟨p, hp, hp0⟩
  obtain ⟨P, hP, rfl⟩ := p.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞 L) (by simp)
  exact ⟨⟨P, hP, by rintro rfl; simp at hp0⟩, rfl⟩

lemma finite_fiber (v : FinPlace K) :
    Set.Finite {w : FinPlace L | w.restrict f = v} :=
  (finite_over L v.p).subset fun _ h => (p_restrict _ f).symm.trans (congrArg p h)

/-- Places over a fixed finite place. -/
def over (v : FinPlace K) (f : K →+* L) : Finset (FinPlace L) :=
  (finite_fiber f v).toFinset

@[simp] lemma mem_over (v : FinPlace K) : w ∈ v.over f ↔ w.restrict f = v := by simp [over]

instance (v : FinPlace K) : Fintype {w : FinPlace L // w.restrict f = v} :=
  (finite_fiber f v).fintype

end FinPlace

namespace Place

/-- Restriction of places. -/
def restrict (w : Place L) (f : K →+* L) : Place K :=
  match w with
  | .finite w => .finite (w.restrict f)
  | .infinite w => .infinite (w.comap f)

@[simp] lemma restrict_finite (w : FinPlace L) (f : K →+* L) :
    (finite w).restrict f = finite (w.restrict f) := rfl

@[simp] lemma restrict_infinite (w : InfinitePlace L) (f : K →+* L) :
    (infinite w).restrict f = infinite (w.comap f) := rfl

variable (w : Place L) (f : K →+* L)

lemma restrict_id : w.restrict (RingHom.id L) = w := by cases w <;> rfl

lemma restrict_comp (z : Place M) (g : L →+* M) (f : K →+* L) :
    z.restrict (g.comp f) = (z.restrict g).restrict f := by cases z <;> rfl

lemma abv_restrict (x : K) : (w.restrict f).abv x = w.abv (f x) := by
  cases w
  · exact FinPlace.abv_restrict ..
  · rfl

lemma restrict_surjective : Function.Surjective (fun w : Place L => w.restrict f) := by
  rintro (v|v)
  · obtain ⟨w, rfl⟩ := FinPlace.restrict_surjective f v
    exact ⟨w, rfl⟩
  · let := f.toAlgebra
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
    exact ⟨w, rfl⟩

lemma finite_fiber (v : Place K) :
    Set.Finite {w : Place L | w.restrict f = v} := by
  cases v with
  | finite v =>
    refine ((FinPlace.finite_fiber f v).image finite).subset ?_
    rintro (w|w) h
    · exact ⟨w, finite.inj h, rfl⟩
    · cases h
  | infinite v =>
    refine (Set.finite_range infinite).subset ?_
    rintro (w|w) h
    · cases h
    · exact ⟨w, rfl⟩

/-- Places over a fixed place. -/
def over (v : Place K) (f : K →+* L) : Finset (Place L) :=
  (finite_fiber f v).toFinset

@[simp] lemma mem_over (v : Place K) : w ∈ v.over f ↔ w.restrict f = v := by simp [over]

instance (v : Place K) : Fintype {w : Place L // w.restrict f = v} :=
  (finite_fiber f v).fintype

end Place

end OAI.NumberTheory.Langlands

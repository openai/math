module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Apple
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Availability of all algebraic sites

Principalization after finite extension makes every point on the projective
line presentable by an integral unimodular pair.
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.NumberField

namespace LField

open scoped nonZeroDivisors

variable {F : LField}

private lemma larger (F : LField) (x : AlgClosure ℚ) :
    ∃ K ≥ F, x ∈ K.subfield := by
  obtain ⟨E, y, rfl⟩ := exists_emb x
  exact ⟨F ⊔ E, le_sup_left, (subfield_le.mpr le_sup_right) (E.emb_mem_subfield _)⟩

/-- Pass to a finite extension to principalize one ideal. -/
private lemma principal (I : Ideal (𝓞 F)) (hne : I ≠ 0) :
    ∃ K : LField, ∃ h : F ≤ K, ∃ a : 𝓞 K,
      I.map (RingOfIntegers.mapRingHom (incl h)) = Ideal.span {a} := by
  let J : (Ideal (𝓞 F))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hne⟩
  let n := Fintype.card (ClassGroup (𝓞 F))
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨b, hb⟩ : ∃ b, I ^ n = Ideal.span {b} := by
    have hm : ClassGroup.mk0 (J ^ n) = 1 := by rw [map_pow]; exact pow_card_eq_one
    exact ((ClassGroup.mk0_eq_one_iff (J ^ n).property).mp hm).1
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (F.emb b) hn
  obtain ⟨K, hK, hxK⟩ := larger F x
  obtain ⟨y, rfl⟩ := mem_subfield.mp hxK
  let f := RingOfIntegers.mapRingHom (incl hK)
  have hy : y ^ n = (f b : K) :=
    K.emb.injective (by rw [map_pow, hx]; exact (emb_incl hK _).symm)
  let a : 𝓞 K := ⟨y, IsIntegral.of_pow hn (hy ▸ (f b).property)⟩
  refine ⟨K, hK, a, pow_left_injective hn.ne' ?_⟩
  have ha : a ^ n = f b := RingOfIntegers.ext hy
  beta_reduce
  rw [← Ideal.map_pow, hb, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, ha]

private lemma as_ratio (x : AlgClosure ℚ) : ∃ (K : LField) (d n : 𝓞 K),
    K.emb n = K.emb d * x ∧ IsCoprime d n := by
  obtain ⟨F, _, hx⟩ := larger ⊥ x
  obtain ⟨x, rfl⟩ := mem_subfield.mp hx
  obtain ⟨t, s, hs, e⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have hs0 : (s : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hs
  have e' : (t : F) = (s : F) * x := ((div_eq_iff hs0).mp e).trans (mul_comm ..)
  have hI : Ideal.span {s, t} ≠ 0 := by
    intro h
    have : s ∈ Ideal.span {s, t} := Ideal.subset_span (by simp)
    rw [h, Ideal.zero_eq_bot, Ideal.mem_bot] at this
    exact nonZeroDivisors.ne_zero hs this
  obtain ⟨K, hK, a, eq⟩ := principal _ hI
  let f := RingOfIntegers.mapRingHom (incl hK)
  rw [Ideal.map_span, Set.image_pair] at eq
  obtain ⟨d, hd⟩ : a ∣ f s :=
    Ideal.mem_span_singleton.mp (eq ▸ Ideal.subset_span (by simp [f]))
  obtain ⟨n, hn⟩ : a ∣ f t :=
    Ideal.mem_span_singleton.mp (eq ▸ Ideal.subset_span (by simp [f]))
  have fs0 : (f s : K) ≠ 0 := (map_ne_zero (incl hK)).mpr hs0
  have m (x y : 𝓞 K) : ((x * y : 𝓞 K) : K) = x * y := rfl
  rw [hd, m] at fs0
  have ha : (a : K) ≠ 0 := left_ne_zero_of_mul fs0
  have eqn : (n : K) = (d : K) * incl hK x := by
    apply mul_left_cancel₀ ha
    rw [← mul_assoc, ← m, ← m, ← hn, ← hd]
    change incl hK (t : F) = incl hK (s : F) * _
    rw [e', map_mul]
  refine ⟨K, d, n, by rw [eqn, map_mul, emb_incl], ?_⟩
  have : a ∈ Ideal.span {f s, f t} := eq ▸ Ideal.subset_span (by simp)
  obtain ⟨u, v, h⟩ := Ideal.mem_span_pair.mp this
  refine ⟨u, v, mul_left_cancel₀ (show a ≠ 0 by exact_mod_cast ha) ?_⟩
  rw [mul_add, mul_left_comm _ u d, mul_left_comm _ v n, ← hd, ← hn, h, mul_one]

end LField

namespace ArithmeticIntersections.Toric.Apple

open Filter

theorem present (P : Apple) : P.Present := by
  obtain ⟨F, d, n, l, u, v, e⟩ :
      ∃ (F : LField) (d n : 𝓞 F), P.Line (κ F d) (κ F n) ∧ IsCoprime d n := by
    rcases P with ⟨_|x⟩
    · exact ⟨⊥, 0, 1, map_zero _, 0, 1, by simp⟩
    · exact LField.as_ratio x
  refine ⟨F, !![d, n; -v, u], !![u, -n; v, d], ?_, l⟩
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · linear_combination e
  · linear_combination e

theorem eventually_over (P : Apple) : ∀ᶠ F : GField in atTop, P.Over F := by
  obtain ⟨F, h⟩ : ∃ F, P.Over F := above fun _ ↦ present _
  exact (eventually_ge_atTop F.normal).mono fun _ hi ↦ h.mono (LField.normal_le.mp hi)

end ArithmeticIntersections.Toric.Apple
end OAI.NumberTheory.Langlands

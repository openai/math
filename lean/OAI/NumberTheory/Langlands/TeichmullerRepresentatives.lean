module

public import OAI.NumberTheory.Langlands.LocalFieldIntegers

import Mathlib.FieldTheory.Finite.Basic

/-!
# Teichmüller representatives

For a nonarchimedean local field there is an elementary compactness
argument: the q-th power map preserves each residue class and strictly
decreases distances there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open IsLocalRing

section

variable {K : Type} [NormedField K] [IsUltrametricDist K]

lemma integers.residue_eq {x y : integers K} :
    residue _ x = residue _ y ↔ dist (x : K) y < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, integers.mem_maximalIdeal, dist_eq_norm_sub]
  rfl

lemma integers.isClosed_residue (x : resField K) :
    IsClosed {y : integers K | residue _ y = x} := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  simp only [integers.residue_eq]
  exact (IsUltrametricDist.isClosed_ball (x : K) 1).preimage continuous_subtype_val

lemma integers.pow_closer {n : ℕ} (hn : (n : resField K) = 0) {x y : integers K}
    (hr : residue _ x = residue _ y) (hne : x ≠ y) :
    dist (x ^ n) (y ^ n) < dist x y := by
  let g := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have hz : residue _ g = 0 := by
    rw [RingHom.map_geom_sum₂, hr, geom_sum₂_self, hn, zero_mul]
  have hz' : ‖(g : K)‖ < 1 :=
    integers.mem_maximalIdeal.mp ((residue_eq_zero_iff _).mp hz)
  have : 0 < dist x y := dist_pos.mpr hne
  rw [dist_eq_norm_sub] at this
  rw [dist_eq_norm_sub, ← geom_sum₂_mul, dist_eq_norm_sub]
  change ‖(g : K) * _‖ < _
  rw [norm_mul]
  exact mul_lt_of_lt_one_left this hz'

/-- Zero or a root of unity of order prime to residue characteristic. -/
def IsTeich (x : integers K) : Prop :=
  x = 0 ∨ ∃ n : ℕ, (n : resField K) ≠ 0 ∧ x ^ n = 1

namespace IsTeich

variable {x y : integers K}

lemma zero : IsTeich (0 : integers K) := .inl rfl

lemma one : IsTeich (1 : integers K) := .inr ⟨1, by simp, one_pow _⟩

lemma eq_zero (hx : IsTeich x) (h : residue _ x = 0) : x = 0 := by
  rcases hx with hx | ⟨n, hn, hpow⟩
  · exact hx
  have hne : n ≠ 0 := by rintro rfl; simp at hn
  exact ((zero_ne_one' (resField K)) (by
    simpa [h, zero_pow hne] using congrArg (residue _) hpow)).elim

lemma ext (hx : IsTeich x) (hy : IsTeich y) (h : residue _ x = residue _ y) : x = y := by
  by_cases hz : residue _ y = 0
  · rw [hy.eq_zero hz, hx.eq_zero (h.trans hz)]
  rcases hy with rfl | ⟨m, hm, hm'⟩
  · exact (hz (map_zero _)).elim
  rcases hx with rfl | ⟨n, hn, hn'⟩
  · exact (hz (h.symm.trans (map_zero _))).elim
  let g := ∑ i ∈ Finset.range (n*m), x ^ i * y ^ (n*m - 1 - i)
  have hgne : residue _ g ≠ 0 := by
    rw [RingHom.map_geom_sum₂, h, geom_sum₂_self, Nat.cast_mul]
    exact mul_ne_zero (mul_ne_zero hn hm) (pow_ne_zero _ hz)
  have hg : g ≠ 0 := fun h0 ↦ hgne (by rw [h0, map_zero])
  apply sub_eq_zero.mp
  suffices g * (x - y) = 0 from (mul_eq_zero.mp this).resolve_left hg
  rw [geom_sum₂_mul, pow_mul, hn', one_pow, mul_comm n m, pow_mul, hm', one_pow, sub_self]

lemma mul (hx : IsTeich x) (hy : IsTeich y) : IsTeich (x*y) := by
  rcases hx with rfl | ⟨n, hn, hn'⟩
  · simpa only [zero_mul] using (zero (K := K))
  rcases hy with rfl | ⟨m, hm, hm'⟩
  · simpa only [mul_zero] using (zero (K := K))
  refine .inr ⟨n*m, by rw [Nat.cast_mul]; exact mul_ne_zero hn hm, ?_⟩
  rw [mul_pow, pow_mul, hn', one_pow, mul_comm n m, pow_mul, hm', one_pow, one_mul]

lemma map (hx : IsTeich x) {L : Type} [NormedField L] [IsUltrametricDist L]
    (f : integers K →+* integers L) [IsLocalHom f] : IsTeich (f x) := by
  rcases hx with rfl | ⟨n, hn, hn'⟩
  · exact .inl (map_zero f)
  refine .inr ⟨n, ?_, by rw [← map_pow, hn', map_one]⟩
  rw [← map_natCast (ResidueField.map f)]
  exact (map_ne_zero _).mpr hn

end IsTeich

end

section

variable (K : Type) [NormedField K] [IsUltrametricDist K]

/-- The field admits Teichmüller representatives of this form. -/
class HasTeich : Prop where
  exists_teich (x : resField K) : ∃ t : integers K, residue _ t = x ∧ IsTeich t

variable [HasTeich K]

/-- Teichmüller lifting. -/
@[no_expose] def teich : resField K →*₀ integers K :=
  let t x := (HasTeich.exists_teich x).choose
  have hr x : residue (integers K) (t x) = x := (HasTeich.exists_teich x).choose_spec.1
  have ht x : IsTeich (t x) := (HasTeich.exists_teich x).choose_spec.2
  { toFun := t
    map_zero' := (ht _).ext .zero (by rw [hr, map_zero])
    map_one' := (ht _).ext .one (by rw [hr, map_one])
    map_mul' x y := (ht _).ext ((ht x).mul (ht y)) (by rw [hr, map_mul, hr, hr]) }

variable {K}

@[simp] lemma residue_teich (x : resField K) : residue _ (teich K x) = x :=
  (HasTeich.exists_teich x).choose_spec.1

lemma isTeich_teich (x : resField K) : IsTeich (teich K x) :=
  (HasTeich.exists_teich x).choose_spec.2

lemma IsTeich.teich_residue {x : integers K} (hx : IsTeich x) :
    teich K (residue _ x) = x :=
  (isTeich_teich _).ext hx (residue_teich _)

lemma teich_injective : Function.Injective (teich K) :=
  Function.LeftInverse.injective residue_teich

variable (L : Type) [NormedField L] [IsUltrametricDist L] [HasTeich L]
  [Algebra K L] [NormSMulClass K L]

lemma algebraMap_teich (x : resField K) :
    algebraMap (integers K) (integers L) (teich K x) =
      teich L (algebraMap (resField K) (resField L) x) := by
  apply IsTeich.ext ((isTeich_teich x).map _) (isTeich_teich _)
  rw [residue_teich, ← ResidueField.algebraMap_residue, residue_teich]

end

section

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma cast_resCard : (resCard K : resField K) = 0 := by
  rw [← nsmul_one]
  let := Fintype.ofFinite (resField K)
  rw [resCard, Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero

lemma pow_resCard (x : resField K) : x ^ resCard K = x := by
  let := Fintype.ofFinite (resField K)
  rw [resCard, Nat.card_eq_fintype_card, FiniteField.pow_card]

instance : HasTeich K where
  exists_teich x := by
    let q := resCard K
    let f (t : integers K) := dist (t ^ q) t
    obtain ⟨t, ht, hmin⟩ := (integers.isClosed_residue x).isCompact.exists_isMinOn
      (residue_surjective x) (show Continuous f by unfold f; fun_prop).continuousOn
    change residue _ t = x at ht
    have hs : residue _ (t ^ q) = x := by rw [map_pow, ht]; exact pow_resCard K x
    have he : t ^ q = t := by
      by_contra hn
      exact (integers.pow_closer (cast_resCard K) (hs.trans ht.symm) hn).not_ge (hmin hs)
    refine ⟨t, ht, ?_⟩
    by_cases hz : t = 0
    · exact .inl hz
    have hq : 1 ≤ q := (one_lt_resCard K).le
    refine .inr ⟨q - 1, ?_, ?_⟩
    · rw [Nat.cast_sub hq, Nat.cast_one, cast_resCard, zero_sub]
      exact neg_ne_zero.mpr one_ne_zero
    · apply mul_right_cancel₀ hz
      rw [← pow_succ, Nat.sub_add_cancel hq, he, one_mul]

end

end OAI.NumberTheory.Langlands

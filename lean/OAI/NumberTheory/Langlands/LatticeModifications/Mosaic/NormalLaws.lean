module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicNormal

/-! # Properties of the normal polynomial -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open PowerSeries

variable {n : ℕ} {E : Type} {w : List (Step n E)}
variable (a : Mosaic w) {A B : Type*} [CommRing A] [CommRing B]

variable (x : Fin w.length → A)

lemma c_zero : a.c x 0 = 1 := by
  rw [c, coeff_zero_eq_constantCoeff]
  let h := Units.map (constantCoeff (R := A)).toMonoidHom
  have hl z : h (cLine z) = 1 := by
    apply Units.ext
    change constantCoeff _ = 1
    simp [coe_cLine]
  have e : h (a.series x) = 1 := by simp [series, seriesBlock, hl]
  exact congrArg Units.val e

lemma normal_defect (d : A) :
    a.normal x d = a.c x a.dim - d * a.defect x d := by
  rw [normal, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm,
    sub_eq_add_neg, ← neg_mul, defect, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [mul_left_comm (-d), ← pow_succ', Nat.sub_add_cancel]
  rw [Finset.mem_range] at hj
  omega

lemma normal_zero : a.normal x 0 = a.c x a.dim := by rw [normal_defect, zero_mul, sub_zero]

lemma normal_sub (d : A) : a.normal x 0 - a.normal x d = d * a.defect x d := by
  rw [normal_zero, normal_defect, sub_sub_cancel]

variable (f : A →+* B)

private lemma map_root (b : Polygon w) i r :
    f (root x b i r) = root (f ∘ x) b i r := by cases r <;> simp [root]

lemma map_c (j : ℕ) : f (a.c x j) = a.c (f ∘ x) j := by
  have hl z : Units.map (map f).toMonoidHom (cLine z) = cLine (f z) := by
    apply Units.ext
    simp [coe_cLine]
  have e : Units.map (map f).toMonoidHom (a.series x) = a.series (f ∘ x) := by
    simp only [series, seriesBlock, map_prod, map_zpow, hl, map_sub, map_root]
  rw [c, c, ← e]
  exact (coeff_map ..).symm

lemma map_normal (d : A) : f (a.normal x d) = a.normal (f ∘ x) (f d) := by
  simp [normal, map_c]

lemma map_defect (d : A) : f (a.defect x d) = a.defect (f ∘ x) (f d) := by
  simp [defect, map_c]

lemma c_smul (s : A) (j : ℕ) : a.c (s • x) j = s^j * a.c x j := by
  have hl z : Units.map (rescale s).toMonoidHom (cLine z) = cLine (s*z) := by
    apply Units.ext
    have hc : rescale s (C z) = C z := by
      ext i
      cases i <;> simp [coeff_rescale, coeff_C]
    simp [coe_cLine, rescale_X, hc]
    ac_rfl
  have hr b i r : s * root x b i r = root (s • x) b i r := by
    cases r <;> simp [root]
  have e : Units.map (rescale s).toMonoidHom (a.series x) = a.series (s • x) := by
    simp only [series, seriesBlock, map_prod, map_zpow, hl, mul_sub, hr]
  rw [c, ← e]
  exact coeff_rescale ..

private lemma aux (s d : A) (m k : ℕ) (le : k ≤ m+1) :
    (∑ j ∈ Finset.range k, a.c (s • x) j * (-(s*d))^(m-j)) =
      s^m * ∑ j ∈ Finset.range k, a.c x j * (-d)^(m-j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj : j ≤ m := Nat.le_of_lt_succ ((Finset.mem_range.mp hj).trans_le le)
  rw [c_smul, ← mul_neg, mul_pow, mul_mul_mul_comm, ← pow_add,
    Nat.add_sub_of_le hj]

lemma normal_smul (s d : A) :
    a.normal (s • x) (s*d) = s^a.dim * a.normal x d :=
  aux a x s d _ _ le_rfl

lemma defect_smul (s d : A) :
    a.defect (s • x) (s*d) = s^(a.dim - 1) * a.defect x d := by
  simpa only [defect, Nat.sub_right_comm a.dim 1] using
    aux a x s d (a.dim - 1) a.dim (by omega)


lemma normal_empty (d : A) : a.normal (0 : Fin w.length → A) d = (-d)^a.dim := by
  rw [normal, Finset.sum_eq_single 0 _ (by simp)]
  · rw [c_zero, one_mul, Nat.sub_zero]
  · intro j _ ne
    rw [show a.c (0 : Fin w.length → A) j = 0 by
      simpa [ne] using a.c_smul (0 : Fin w.length → A) 0 j, zero_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

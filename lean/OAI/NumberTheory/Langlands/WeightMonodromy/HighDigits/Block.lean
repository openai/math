module

public import OAI.NumberTheory.Langlands.Jordan.Count
public import OAI.NumberTheory.Langlands.Jordan.Spectrum
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Largest Jordan block

The equivalences between: root multiplicity of minimal polynomial,
stabilization exponent for generalized eigenspace, maximum block
size as in Jordan.count. And (maximizing over roots) nilpotence index
of the nilpotent part.

For tensor square of an invertible operator in characteristic zero,
the excess (largest block size minus one) doubles.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

open Module Function
open Jordan hiding C
open Polynomial
open scoped TensorProduct

variable {k V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

omit [FiniteDimensional k V] in
private lemma gen_aeval (A : End k V) (x : k) (n : ℕ) (v : V) :
    v ∈ A.genEigenspace x n ↔ aeval A ((X - C x)^n) v = 0 := by
  rw [End.mem_genEigenspace_nat, LinearMap.mem_ker, map_pow, map_sub, aeval_X,
    aeval_C, Algebra.algebraMap_eq_smul_one]

theorem mult_le_iff (A : End k V) (x : k) (n : ℕ) :
    rootMultiplicity x (minpoly k A) ≤ n ↔
      A.genEigenspace x n = A.maxGenEigenspace x := by
  have hp := minpoly.ne_zero (IsIntegral.of_finite k A)
  obtain ⟨q, e, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp x
  let m := rootMultiplicity x (minpoly k A)
  change _ = (X - C x)^m * q at e
  constructor
  · intro le
    suffices hm : A.genEigenspace x m = A.maxGenEigenspace x from
      le_antisymm (A.genEigenspace_le_maximal x n)
        (le_trans hm.ge (Jordan.genEigenspace_mono A x le))
    obtain ⟨a, b, h⟩ := (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr hq
    have bzt : (X - C x)^m = a * (X - C x)^(m+1) + b * minpoly k A := by
      rw [e]
      linear_combination -((X - C x)^m) * h
    refine genEigenspace_stable A x m (fun v hv => ?_)
    rw [gen_aeval] at hv ⊢
    rw [bzt, map_add, map_mul, map_mul, minpoly.aeval, mul_zero, add_zero,
      End.mul_apply, hv, map_zero]
  · intro stable
    have d : minpoly k A ∣ (X - C x)^n * q := by
      apply minpoly.dvd
      rw [map_mul]
      ext v
      rw [LinearMap.zero_apply, End.mul_apply, ← gen_aeval, stable]
      apply A.genEigenspace_le_maximal x m
      rw [gen_aeval, ← End.mul_apply, ← map_mul, ← e, minpoly.aeval, LinearMap.zero_apply]
    have ne : q ≠ 0 := by rintro rfl; simp at hq
    rw [e, mul_dvd_mul_iff_right ne] at d
    have l := natDegree_le_of_dvd d (pow_ne_zero _ (X_sub_C_ne_zero x))
    simpa [natDegree_pow] using l

/-- Power `n` of the nilpotent part. -/
def defect (A : End k V) (n : ℕ) : End k V := (A - ss A) ^ n

theorem mult_le_count (A : End k V) (x : k) (n : ℕ) :
    rootMultiplicity x (minpoly k A) ≤ n ↔ ∀ m ≥ n, Jordan.count A x m = 0 := by
  classical
  constructor
  · intro h m le
    apply count_of_stable
    rw [(nullity_eq_count_roots_iff A x m).mpr ((mult_le_iff ..).mp (h.trans le))]
    exact nullity_le_count_roots ..
  intro h
  rw [mult_le_iff, ← nullity_eq_count_roots_iff]
  apply nullity_eq_count_of_le
  rw [nullity_eq_sum A x le_rfl, nullity_eq_sum A x le_rfl]
  apply le_of_eq
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases lt_or_ge m n with lt | le
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
  · rw [h m le, mul_zero, mul_zero]

section Defect

variable [IsAlgClosed k]

theorem defect_zero_iff (A : End k V) (n : ℕ) :
    defect A n = 0 ↔ ∀ x : k, rootMultiplicity x (minpoly k A) ≤ n := by
  simp only [mult_le_iff]
  constructor
  · intro h x
    refine le_antisymm (A.genEigenspace_le_maximal ..) fun v hv => ?_
    rw [End.mem_genEigenspace_nat, LinearMap.mem_ker,
      pow_shift_eq ((eigenspace_ss A x).symm ▸ hv)]
    change defect A n v = _
    rw [h, LinearMap.zero_apply]
  intro h
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← iSup_max A (IsAlgClosed.splits _)]
  refine iSup_le fun x v hv => ?_
  rw [LinearMap.mem_ker, defect,
    ← pow_shift_eq ((eigenspace_ss A x).symm ▸ hv), ← LinearMap.mem_ker,
    ← End.mem_genEigenspace_nat, h x]
  exact hv

/-- Largest Jordan block size (0 in dimension zero). -/
def largest (A : End k V) : ℕ := nilpotencyClass (A - ss A)

theorem largest_le_iff (A : End k V) (n : ℕ) : largest A ≤ n ↔ defect A n = 0 :=
  ⟨fun h => pow_eq_zero_of_le h (pow_nilpotencyClass (nilpotent_sub A)), fun h => Nat.sInf_le h⟩

theorem largest_le_mult (A : End k V) (n : ℕ) :
    largest A ≤ n ↔ ∀ x : k, rootMultiplicity x (minpoly k A) ≤ n := by
  rw [largest_le_iff, defect_zero_iff]

theorem largest_le_count (A : End k V) (n : ℕ) :
    largest A ≤ n ↔ ∀ (x : k) m, n ≤ m → Jordan.count A x m = 0 := by
  simp only [largest_le_mult, mult_le_count]

theorem largest_pos (A : End k V) [Nontrivial V] : 0 < largest A :=
  pos_nilpotencyClass_iff.mpr (nilpotent_sub A)

theorem largest_le_one (A : End k V) : largest A ≤ 1 ↔ A.IsSemisimple := by
  rw [largest_le_iff, defect, pow_one, sub_eq_zero, eq_comm, ss_eq_self]

variable {A : End k V} {B : End k W}

lemma intertwine_defect (f : V →ₗ[k] W) (h : Semiconj f A B) (n : ℕ) :
    Semiconj f (defect A n) (defect B n) := by
  refine intertwine_pow f ?_ n
  intro v
  change f (A v - ss A v) = B (f v) - ss B (f v)
  rw [map_sub, h v, semiconj_ss f h v]

lemma largest_le_quotient (f : V →ₗ[k] W) (h : Semiconj f A B) (hs : Surjective f) :
    largest B ≤ largest A := by
  rw [largest_le_iff]
  ext w
  obtain ⟨v, rfl⟩ := hs w
  rw [← intertwine_defect f h _ v, (largest_le_iff A _).mp le_rfl,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

lemma largest_lewise (n : ℕ) (A : End k V)
    (h : ∀ v : V, (∀ (W : Type) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (B : End k W) (f : V →ₗ[k] W), Semiconj f A B → largest B ≤ n → f v = 0) → v = 0) :
    largest A ≤ n := by
  rw [largest_le_iff]
  ext v
  refine h _ ?_
  intro W _ _ _ B f hf le
  rw [intertwine_defect f hf n v, (largest_le_iff B _).mp le, LinearMap.zero_apply]

lemma largest_smul (A : End k V) {x : k} (hx : x ≠ 0) : largest (x • A) = largest A := by
  suffices ∀ n, largest (x • A) ≤ n ↔ largest A ≤ n from
    le_antisymm ((this _).mpr le_rfl) ((this _).mp le_rfl)
  intro n
  rw [largest_le_iff, largest_le_iff, defect, defect, ss_smul, ← smul_sub, smul_pow,
    smul_eq_zero_iff_right (pow_ne_zero _ hx)]

lemma largest_prod_bound {n} (ha : largest A ≤ n) (hb : largest B ≤ n) :
    largest (LinearMap.prodMap A B) ≤ n :=
  largest_lewise _ _ (fun _ h =>
    Prod.ext (h _ A (LinearMap.fst ..) (fun _ => rfl) ha)
      (h _ B (LinearMap.snd ..) (fun _ => rfl) hb))

lemma largest_pi_bound {I : Type} [Finite I] {Z : I → Type}
    [∀ i, AddCommGroup (Z i)] [∀ i, Module k (Z i)] [∀ i, FiniteDimensional k (Z i)]
    {T : ∀ i, End k (Z i)} {n} (h : ∀ i, largest (T i) ≤ n) :
    largest (LinearMap.piMap T) ≤ n :=
  largest_lewise _ _ (fun _ eq => funext fun i =>
    eq _ (T i) (LinearMap.proj i) (fun _ => rfl) (h i))

local infixr:100 " ⊗ₑ " => TensorProduct.map

private lemma defect_tensor (A : End k V) (t : ℕ) :
    defect (A ⊗ₑ A) t =
      ∑ i ∈ Finset.range (t+1),
        (t.choose i : k) •
          ((defect A i * (ss A)^(t-i)) ⊗ₑ (A^i * defect A (t-i))) := by
  have e : (A ⊗ₑ A) - (ss A ⊗ₑ ss A) =
      ((A - ss A) ⊗ₑ A) + (ss A ⊗ₑ (A - ss A)) := by
    ext v w
    simp [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  have hc := commute_ss_self A
  have h : Commute ((A - ss A) ⊗ₑ A) (ss A ⊗ₑ (A - ss A)) := by
    unfold Commute SemiconjBy
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul,
      (hc.sub_left (Commute.refl _)).eq,
      ((Commute.refl A).sub_right hc).eq]
  rw [defect, ss_tensor, e, h.add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.map_pow, TensorProduct.map_pow, ← TensorProduct.map_mul,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul', defect, defect]

lemma tensor_upper (A : End k V) {m} (h : largest A ≤ m+1) :
    largest (A ⊗ₑ A) ≤ 2*m+1 := by
  rw [largest_le_iff, defect_tensor]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases lt_or_ge m i with hi | hi
  · rw [(largest_le_iff A i).mp (h.trans hi), zero_mul]
    simp
  · rw [(largest_le_iff A (2*m+1-i)).mp (by omega), mul_zero]
    simp

omit [FiniteDimensional k V] [IsAlgClosed k] in
private lemma tensor_ne {A B : End k V} (ha : A ≠ 0) (hb : B ≠ 0) :
    (A ⊗ₑ B) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv
  intro e
  apply hb
  ext w
  have t : A v ⊗ₜ[k] B w = 0 := by
    rw [← TensorProduct.map_tmul, e, LinearMap.zero_apply]
  have u := congrArg (fun z => TensorProduct.lid k V ((f ⊗ₑ LinearMap.id) z)) t
  simpa [hf] using u

private lemma ss_unit (ha : IsUnit A) : IsUnit (ss A) := by
  obtain ⟨u, rfl⟩ := ha
  have h : Commute (u : End k V) ↑u⁻¹ := (u.mul_inv).trans (u.inv_mul).symm
  refine ⟨⟨ss ↑u, ss ↑u⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← ss_mul h, u.mul_inv, ss_one]
  · rw [← ss_mul h.symm, u.inv_mul, ss_one]

lemma tensor_exact [CharZero k] (ha : IsUnit A) {m} (h : largest A = m+1) :
    largest (A ⊗ₑ A) = 2*m+1 := by
  refine le_antisymm (tensor_upper A h.le) (Nat.succ_le_iff.mpr ?_)
  rw [← not_le, largest_le_iff, defect_tensor, Finset.sum_eq_single_of_mem m
    (Finset.mem_range.mpr (by omega))]
  · rw [show 2*m-m = m by omega]
    have ne := (largest_le_iff A m).not.mp (by omega)
    exact smul_ne_zero (by exact_mod_cast (Nat.choose_pos (by omega)).ne')
      (tensor_ne (((ss_unit ha).pow _).mul_left_eq_zero.not.mpr ne)
        ((ha.pow _).mul_right_eq_zero.not.mpr ne))
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with lt | gt
    · rw [(largest_le_iff A (2*m-i)).mp (by omega), mul_zero]
      simp
    · rw [(largest_le_iff A i).mp (by omega), zero_mul]
      simp

end Defect
end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

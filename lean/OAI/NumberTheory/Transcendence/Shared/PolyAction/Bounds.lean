module

public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# Bounds on substitution matrices

A general rule transports additive and (graded) multiplicative bounds. Consequences
include coefficient ring degree bounds and ultrametric bounds. We also give norm
bounds, via weighted ℓ¹ as well as the scoped norm instance; these bound even sums
of norms on a row.

For perturbation bounds, we include general Lipschitz estimates in `MvPolynomial`.
These compare evaluations with the variables perturbed, paying an extra factor of
the degree. In the matrix case this gives estimates for perturbing the affine
coefficients (or a general substitution).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}

section Graded

variable [CommSemiring R]

lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))

lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb

lemma totalDegree_coeff_monoEval_le {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    (coeff n (monoEval m f)).totalDegree ≤ m.degree * d :=
  coeff_monoEval_graded (fun m a => totalDegree a ≤ m.degree * d)
    (by simp) (by simp)
    (fun ha hb => (totalDegree_add ..).trans (max_le ha hb))
    (fun ha hb => by rw [map_add, add_mul]; exact (totalDegree_mul ..).trans (add_le_add ha hb))
    (fun i n => by simpa using hf i n) m n

lemma totalDegree_subMat_le (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d) (i j) :
    (subMat out inp f i j).totalDegree ≤ (out i).degree * d :=
  totalDegree_coeff_monoEval_le hf _ _

lemma totalDegree_affMat_le [Fintype σ] {k : ℕ}
    {M : Matrix τ σ (MvPolynomial υ R)} {b : τ → MvPolynomial υ R}
    (hM : ∀ i j, (M i j).totalDegree ≤ k)
    (hb : ∀ i, (b i).totalDegree ≤ k)
    (m : Mon τ d) (n : Mon σ d) :
    (affMat d M b m n).totalDegree ≤ d * k :=
  (totalDegree_subMat_le Mon.val Mon.val (f := affine M b)
    (fun i => coeff_affine_prop (fun a => totalDegree a ≤ k) (by simp) (hM i) (hb i)) m n).trans
    (Nat.mul_le_mul_right k m.le)

end Graded

section Seminorm

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}

lemma seminorm_coeff_monoEval_nonarch_le (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 0 ≤ B) {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, v (coeff n (f i)) ≤ B)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add, pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n

lemma seminorm_affMat_nonarch_le [Fintype σ] (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, v (M i j) ≤ B) (hb : ∀ i, v (b i) ≤ B)
    (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)

open scoped NNReal

lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl

lemma sum_le_l1 (v : F) (r : σ → ℝ≥0) [Fintype I]
    {idx : I → σ →₀ ℕ} (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) ≤ l1 v r p := by
  classical
  let s := Finset.univ.image idx
  rw [l1_apply_of_support_subset v r (show p.support ⊆ s ∪ p.support from Finset.subset_union_right)]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => mul_nonneg (apply_nonneg ..) (radiusWeight_nonneg ..)))
  rw [Finset.sum_image hi.injOn]

lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩

lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))

lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)

lemma sum_seminorm_subMat_le [Fintype J] (h1 : v 1 ≤ 1)
    {f : τ → MvPolynomial σ R}
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} (hf : ∀ i, l1 v r (f i) ≤ s i)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, v (subMat out inp f i j) * radiusWeight r (inp j) ≤ radiusWeight s (out i) :=
  (sum_le_l1 v r hi (monoEval (out i) f)).trans
    (seminorm_monoEval_le (by simpa) hf (out i))

lemma sum_seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j) * r j) + v (b i) ≤ s i) (m : Mon τ d) :
    ∑ n, v (affMat d M b m n) * radiusWeight r n.val ≤ radiusWeight s m.val :=
  sum_seminorm_subMat_le h1 (f := affine M b)
    (by simpa only [l1_affine] using h) Mon.val Mon.val_injective m

lemma seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j)) + v (b i) ≤ B) (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (coeff_le_l1 v n.val (monoEval m.val (affine M b))).trans <|
    (seminorm_monoEval_le_pow (by simpa) (zero_le_one.trans hB)
      (fun i => by simpa [l1_affine] using h i) _).trans
      (pow_le_pow_right₀ hB m.le)

end Seminorm

section Norm

variable [SeminormedCommRing R]

lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]

lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp

lemma sum_norm_coeff_le [Fintype I] {idx : I → σ →₀ ℕ}
    (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, ‖coeff (idx i) p‖ ≤ ‖p‖ := by
  rw [norm_eq_l1]
  simpa using sum_le_l1 (SeminormedRing.toRingSeminorm R) 1 hi p

lemma sum_norm_coeffVec_le [Finite σ] (d : ℕ) (p : MvPolynomial σ R) :
    ∑ m, ‖coeffVec d p m‖ ≤ ‖p‖ :=
  sum_norm_coeff_le Mon.val_injective p

lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]

lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]

lemma norm_affine_le [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (i : τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1 : ℝ) * B := by
  rw [norm_affine, add_mul, one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)

lemma norm_affine_linear_le [Fintype σ] {M : Matrix τ σ R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (i : τ) :
    ‖affine M 0 i‖ ≤ Fintype.card σ * B := by
  rw [norm_affine]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)

variable [NormOneClass R]

lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m

lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)

lemma norm_subMat_le (hB : 0 ≤ B)
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (i : I) (j : J) :
    ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (norm_coeff_le ..).trans (norm_monoEval_le hB hf _)

lemma sum_norm_subMat_le (hB : 0 ≤ B) [Fintype J]
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (sum_norm_coeff_le hi _).trans (norm_monoEval_le hB hf _)

variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}

lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m

lemma sum_norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d :=
  sum_norm_affMat_le_of_affine hB (by simpa only [norm_affine]) m

lemma sum_norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m

lemma sum_norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  sum_norm_affMat_le_of_affine
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hB)
    (norm_affine_linear_le hM) m

lemma norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ B ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le_of_sum hB h m)

lemma norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)

lemma norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_linear_le hB hM m)

end Norm

end OAI.NumberTheory.Transcendence.PolyAction

namespace MvPolynomial

open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ τ R S : Type*} {d : ℕ} {B E : ℝ}

section Seminorm

variable [CommRing R] [CommRing S] {F G : Type*}
variable [FunLike F R ℝ] [RingSeminormClass F R ℝ] [FunLike G S ℝ] [RingSeminormClass G S ℝ]
variable {v : F} {w : G} {φ : R →+* S} {x y : σ → S}

/-- Seminorm perturbation bound for variables known to relative errors `E`
(with respect to polyradius `r`, not the values themselves). -/
lemma eval₂Hom_sub_le_l1 {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ r i) (hy : ∀ i, w (y i) ≤ r i)
    (hxy : ∀ i, w (x i - y i) ≤ r i * E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v r p * d * E := by
  conv_lhs => rw [p.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [l1_apply, Finset.sum_mul, Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun m hm => ?_)
  have hd : (m.degree : ℝ) ≤ d := by exact_mod_cast (degree_le_totalDegree hm).trans hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r m))) hE)

  clear hd hm hp
  change w (eval₂Hom φ x (monomial m (p.coeff m)) - eval₂Hom φ y
    (monomial m (p.coeff m))) ≤ v (p.coeff m) * radiusWeight r m * m.degree * E
  generalize p.coeff m = a
  induction m using Finsupp.induction_single_one with
  | zero =>
    change w (eval₂Hom φ x (C a) - eval₂Hom φ y (C a)) ≤ _
    simp
  | step m i ih =>
    have hh : w (eval₂Hom φ y (monomial m a)) ≤ v a * radiusWeight r m := by
      simpa using eval₂Hom_le_l1 hφ hy (monomial m a)
    rw [monomial_add_single, pow_one, map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      ← sub_add_sub_cancel _ (eval₂Hom φ y (monomial m a) * x i), ← sub_mul, ← mul_sub]
    refine (map_add_le_add w ..).trans ?_
    refine (add_le_add
      ((map_mul_le_mul ..).trans (mul_le_mul ih (hx i) (apply_nonneg ..)
        ((apply_nonneg ..).trans ih)))
      ((map_mul_le_mul ..).trans (mul_le_mul hh (hxy i) (apply_nonneg ..)
        ((apply_nonneg ..).trans hh)))).trans ?_
    apply le_of_eq
    simp only [radiusWeight_add, radiusWeight_single, pow_one, map_add, Finsupp.degree_single,
      Nat.cast_add, Nat.cast_one]
    ring

lemma eval₂Hom_sub_le_pow
    (hφ : ∀ a, w (φ a) ≤ v a) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ B) (hy : ∀ i, w (y i) ≤ B)
    (hxy : ∀ i, w (x i - y i) ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v 1 p * (d * B ^ (d - 1)) * E := by
  have hpos : 0 < B := by positivity
  let b : ℝ≥0 := ⟨B, hpos.le⟩
  have he : 0 ≤ E / B := by positivity
  calc
    _ ≤ l1 v (fun _ => b) p * d * (E / B) :=
      eval₂Hom_sub_le_l1 (r := fun _ => b) hφ he hx hy
        (fun i => (hxy i).trans_eq (mul_div_cancel₀ E hpos.ne').symm) hp
    _ ≤ (l1 v 1 p * B ^ d) * d * (E / B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((l1_const_le v (r := b) hB p).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hp) (apply_nonneg ..)))
        (Nat.cast_nonneg _)) he
    _ = _ := by
      cases d with
      | zero => simp
      | succ d =>
        rw [Nat.succ_sub_one, pow_succ]
        linear_combination (l1 v 1 p * B ^ d * (d.succ : ℝ)) * mul_div_cancel₀ E hpos.ne'

end Seminorm

variable [SeminormedCommRing R] [SeminormedCommRing S]

lemma norm_eval₂Hom_sub_le_pow {φ : R →+* S} {x y : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval₂Hom φ x p - eval₂Hom φ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  eval₂Hom_sub_le_pow (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) hφ hB hE hx hy hxy hp

lemma norm_eval_sub_le_pow {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval x p - eval y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hE hx hy hxy hp

lemma norm_bind₁_sub_le_pow {x y : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖bind₁ x p - bind₁ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := C) (by simp) hB hE hx hy hxy hp

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ I J : Type*} {R : Type*} {d : ℕ} {B E : ℝ}

lemma affine_sub [CommRing R] [Fintype σ]
    (M N : Matrix τ σ R) (b c : τ → R) (i : τ) :
    affine M b i - affine N c i = affine (M - N) (b - c) i := by
  simp [affine, sub_mul, Finset.sum_sub_distrib, sub_add_sub_comm]

variable [SeminormedCommRing R] [NormOneClass R]

lemma norm_monoEval_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {m : σ →₀ ℕ} (hm : m.degree ≤ d) :
    ‖monoEval m x - monoEval m y‖ ≤ d * B ^ (d - 1) * E := by
  have hp : (monomial m (1 : R)).totalDegree ≤ d :=
    (totalDegree_monomial_le ..).trans hm
  simpa [monoEval, eval_monomial] using norm_eval_sub_le_pow hB hE hx hy hxy hp

lemma norm_evalVec_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    (m : Mon σ d) :
    ‖evalVec d x m - evalVec d y m‖ ≤ d * B ^ (d - 1) * E :=
  norm_monoEval_sub_le hB hE hx hy hxy m.le

lemma sum_norm_subMat_sub_le [Fintype J] {f g : τ → MvPolynomial σ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B)
    (hfg : ∀ i, ‖f i - g i‖ ≤ E)
    {out : I → τ →₀ ℕ} {inp : J → σ →₀ ℕ} (hi : Function.Injective inp)
    {i : I} (ho : (out i).degree ≤ d) :
    ∑ j, ‖subMat out inp f i j - subMat out inp g i j‖ ≤ d * B ^ (d - 1) * E := by
  simp only [subMat_apply, ← coeff_sub]
  exact (sum_norm_coeff_le hi _).trans (norm_monoEval_sub_le hB hE hf hg hfg ho)

variable [Fintype σ] {M N : Matrix τ σ R} {b c : τ → R}

lemma sum_norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E := by
  apply sum_norm_subMat_sub_le hB hE _ _ _ Mon.val_injective m.le
  · simpa only [norm_affine]
  · simpa only [norm_affine]
  · simpa only [affine_sub, norm_affine]

lemma norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E :=
  le_trans (Finset.single_le_sum (f := fun n => ‖affMat d M b m n - affMat d N c m n‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_sub_le_of_sum hB hE hM hN h m)

end OAI.NumberTheory.Transcendence.PolyAction

namespace OAI.NumberTheory.Transcendence.AGL

open PolyAction MvPolynomial
open scoped MvPolynomialNorm

variable {ι : Type*} [Fintype ι] {d : ℕ}

lemma totalDegree_symPoly_le (m n : Mon ι d) :
    (symPoly ι d m n).totalDegree ≤ d := by
  unfold symPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)

lemma norm_symPoly_le (m n : Mon ι d) :
    ‖symPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)

lemma totalDegree_symInvPoly_le (m n : Mon ι d) :
    (symInvPoly ι d m n).totalDegree ≤ d := by
  unfold symInvPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)

lemma norm_symInvPoly_le (m n : Mon ι d) :
    ‖symInvPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symInvPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)

variable {R : Type*} [SeminormedCommRing R] [NormOneClass R]
variable [DecidableEq ι] {g : AGL ι R} {B : ℝ}

lemma norm_sym_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.lin i j)) (fun i => h (.offset i)) m n

lemma norm_sym_inv_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g⁻¹).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.linInv i j)) (fun i => h (.offsetInv i)) m n

end OAI.NumberTheory.Transcendence.AGL

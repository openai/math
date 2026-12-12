module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import Mathlib.Algebra.MvPolynomial.Equiv
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring

/-!
# Height and size of multivariate polynomials

* `MvSize`: bound on degree, degree of the coefficient field, and
  joint affine height.
* Height of a product.
* Size of a determinant (entries with a common coefficient pool).
* From individual to joint sizes.
* Basic evaluation upper bound.
* Integer version `IntMvSize`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open MvPolynomial Real

variable {ι κ τ : Type*}

lemma finiteRange_mvCoeff {R : Type*} [CommSemiring R] (f : MvPolynomial ι R) :
    (Set.range f.coeff).Finite :=
  (AddMonoidAlgebra.coeff f).finite_range

lemma totalDegree_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : R →+* S} (hσ : Function.Injective σ) (f : MvPolynomial ι R) :
    (map σ f).totalDegree = f.totalDegree := by
  rw [totalDegree, totalDegree, support_map_of_injective _ hσ]

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

@[mk_iff mvSize_iff] structure MvSize (d e h : ℝ) (f : MvPolynomial ι K) : Prop where
  deg : f.totalDegree ≤ d
  extDeg : jointDegree f.coeff ≤ e
  height : affineHeight f.coeff ≤ h

lemma MvSize.mono {d e h d' e' h' : ℝ} {f : MvPolynomial ι K}
    (hf : MvSize d e h f) (hd : d ≤ d') (he : e ≤ e') (hh : h ≤ h') :

    MvSize d' e' h' f :=
  ⟨hf.deg.trans hd, hf.extDeg.trans he, hf.height.trans hh⟩

variable [Algebra.IsAlgebraic ℚ K]

/-! ## Reindexing -/

lemma affineHeight_le_allow_zero {x : κ → K} {y : ι → K} (hx : (Set.range x).Finite)
    (h : ∀ i, y i ∈ insert 0 (Set.range x)) :
    affineHeight y ≤ affineHeight x := by
  refine (Emb.budget_logsAff hx).aff ?_
  intro v i
  rcases h i with h | ⟨j, h⟩
  · rw [h, map_zero]; exact (exp_pos _).le
  · rw [← h]
    exact v.abv_le_exp_logsAff hx j

lemma jointDegree_le_allow_zero {x : κ → K} {y : ι → K} (hx : (Set.range x).Finite)
    (h : ∀ i, y i ∈ insert 0 (Set.range x)) :
    jointDegree y ≤ jointDegree x := by
  refine jointDegree_mono hx fun i ↦ ?_
  rcases h i with h | ⟨j, h⟩
  · rw [h]
    exact zero_mem _
  · rw [← h]
    exact mem_jointField x j

namespace MvSize

variable {d e h : ℝ} {f : MvPolynomial ι K}

lemma select (hf : MvSize d e h f) {g : MvPolynomial κ K}
    (hd : g.totalDegree ≤ d) (hs : ∀ i, coeff i g ∈ insert 0 (Set.range f.coeff)) :
    MvSize d e h g :=
  ⟨hd, (Nat.cast_le.mpr (jointDegree_le_allow_zero (finiteRange_mvCoeff f) hs)).trans hf.extDeg,
    (affineHeight_le_allow_zero (finiteRange_mvCoeff f) hs).trans hf.height⟩

lemma rename (hf : MvSize d e h f) {s : ι → κ} (hs : Function.Injective s) :
    MvSize d e h (rename s f) := by
  refine hf.select ((Nat.cast_le.mpr (totalDegree_rename_le s f)).trans hf.deg) ?_
  intro i
  by_cases hi : i ∈ Set.range (Finsupp.mapDomain s)
  · obtain ⟨j, rfl⟩ := hi
    exact .inr ⟨_, (coeff_rename_mapDomain _ hs ..).symm⟩
  · exact .inl (coeff_rename_eq_zero s f i (fun j h ↦ (hi ⟨j, h⟩).elim))

lemma optionCoeff {f : MvPolynomial (Option ι) K} (hf : MvSize d e h f) (j : ℕ) :
    MvSize d e h ((optionEquivLeft K ι f).coeff j) :=
  hf.select ((Nat.cast_le.mpr (totalDegree_coeff_optionEquivLeft_le ..)).trans hf.deg)
    (fun _ ↦ .inr ⟨_, (optionEquivLeft_coeff_coeff ..).symm⟩)

lemma var (i : ι) : MvSize 1 1 0 (X i : MvPolynomial ι K) := by
  classical
  let y : Unit → K := 1
  have h (j : ι →₀ ℕ) : AddMonoidAlgebra.coeff (X i : MvPolynomial ι K) j ∈ insert 0 (Set.range y) := by
    rw [coeff_X]
    split
    · exact .inr ⟨(), rfl⟩
    · exact .inl rfl
  exact ⟨by simp, (Nat.cast_le.mpr (jointDegree_le_allow_zero (Set.finite_range y) h)).trans
    (by simp [y]),
    (affineHeight_le_allow_zero (Set.finite_range y) h).trans (by simp [y])⟩

end MvSize

lemma jointDegree_sub_le {x y : ι → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    jointDegree (fun i ↦ x i - y i) ≤ jointDegree x * jointDegree y := by
  refine le_trans (jointDegree_mono (finiteRange_sumElim hx hy) ?_) (jointDegree_sumElim_le ..)
  intro i
  exact sub_mem (mem_jointField (Sum.elim x y) (.inl i)) (mem_jointField (Sum.elim x y) (.inr i))

lemma MvSize.sub {d e e' h h' : ℝ} {f g : MvPolynomial ι K}
    (hf : MvSize d e h f) (hg : MvSize d e' h' g) :
    MvSize d (e * e') (log 2 + (h + h')) (f - g) := by
  have p := finiteRange_mvCoeff f
  have q := finiteRange_mvCoeff g
  have he : 0 ≤ e := (Nat.cast_nonneg _).trans hf.extDeg
  constructor
  · refine (Nat.cast_le.mpr (totalDegree_sub ..)).trans ?_
    rw [Nat.cast_max]
    exact max_le hf.deg hg.deg
  · change (jointDegree (fun i => AddMonoidAlgebra.coeff (f - g) i) : ℝ) ≤ _
    simp_rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    refine (Nat.cast_le.mpr (jointDegree_sub_le p q)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hf.extDeg hg.extDeg (Nat.cast_nonneg _) he
  · change affineHeight (fun i => AddMonoidAlgebra.coeff (f - g) i) ≤ _
    simp_rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    exact (affineHeight_sub_le p q).trans (add_le_add le_rfl (add_le_add hf.height hg.height))

omit [Algebra.IsAlgebraic ℚ K] in
lemma mvSize_map_iff {d e h : ℝ} {f : MvPolynomial ι K}
    (σ : K →+* L) : MvSize d e h (map σ f) ↔ MvSize d e h f := by
  have h : (fun x => (map σ f).coeff x) = σ ∘ fun x => f.coeff x := funext (coeff_map σ f)
  simp_rw [mvSize_iff, totalDegree_map_of_injective σ.injective, h, Function.comp_def,
    jointDegree_map, affineHeight_map]

/-! ## Products -/

lemma card_support_exp [Finite ι] {R : Type*} [CommSemiring R] {d : ℝ} {f : MvPolynomial ι R}
    (hd : f.totalDegree ≤ d) :
    f.support.card ≤ exp (Nat.card ι * d) := by
  cases nonempty_fintype ι
  rw [exp_nat_mul, Nat.card_eq_fintype_card]
  refine (Nat.cast_le.mpr f.card_support_le).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity)
    ((add_le_add hd le_rfl).trans (add_one_le_exp d)) _

lemma cast_totalDegree_prod_le {R : Type*} [CommSemiring R] {d : ℝ}
    {s : Finset κ} {f : κ → MvPolynomial ι R} (hd : ∀ j ∈ s, (f j).totalDegree ≤ d) :
    (∏ j ∈ s, f j).totalDegree ≤ s.card * d := by
  refine (Nat.cast_le.mpr (totalDegree_finsetProd ..)).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ hd

namespace Emb

omit [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma abv_mvCoeff_mul_le (v : Emb K) {f g : MvPolynomial ι K} {c a b : ℝ}
    (hc : f.support.card ≤ exp c)
    (hf : ∀ i, v.abv (coeff i f) ≤ exp a)
    (hg : ∀ i, v.abv (coeff i g) ≤ exp b)
    (i : ι →₀ ℕ) :
    v.abv (coeff i (f * g)) ≤ exp (v.arch c + (a + b)) := by
  classical
  rw [f.as_sum, Finset.sum_mul, coeff_sum_apply]
  refine v.abv_sum_le_of_card hc fun j _ ↦ ?_
  change v.abv (AddMonoidAlgebra.coeff (monomial j (f.coeff j) * g) i) ≤ _
  rw [coeff_monomial_mul']
  split
  · exact v.abv_mul_le (hf _) (hg _)
  · rw [map_zero]
    exact (exp_pos _).le

lemma abv_mvCoeff_prod_le (v : Emb K) {s : Finset κ} {f : κ → MvPolynomial ι K}
    {c a : κ → ℝ}
    (hc : ∀ j ∈ s, (f j).support.card ≤ exp (c j))
    (hf : ∀ j ∈ s, ∀ i, v.abv (coeff i (f j)) ≤ exp (a j))
    (i : ι →₀ ℕ) :
    v.abv (coeff i (∏ j ∈ s, f j)) ≤ exp (∑ j ∈ s, (v.arch (c j) + a j)) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, exp_zero, coeff_one_apply]
    split <;> simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, add_assoc]
    rw [Finset.forall_mem_insert] at hc hf
    exact v.abv_mvCoeff_mul_le hc.1 hf.1 (ih hc.2 hf.2) i

end Emb

lemma affineHeight_mvCoeff_prod_le {s : Finset κ} {f : κ → MvPolynomial ι K}
    {c : κ → ℝ}
    (hc : ∀ j ∈ s, 0 ≤ c j)
    (hs : ∀ j ∈ s, (f j).support.card ≤ exp (c j)) :
    affineHeight (∏ j ∈ s, f j).coeff ≤ ∑ j ∈ s, (c j + affineHeight (f j).coeff) :=
  (Emb.Budget.sum fun j hj ↦
    (Emb.budget_arch (hc j hj)).add (Emb.budget_logsAff (finiteRange_mvCoeff (f j)))).aff
      fun v ↦ v.abv_mvCoeff_prod_le hs
        (fun j _ ↦ v.abv_le_exp_logsAff (finiteRange_mvCoeff (f j)))

lemma affineHeight_mvCoeff_prod_le' [Finite ι] {s : Finset κ} {f : κ → MvPolynomial ι K}
    {d h : ℝ} (hd : ∀ j ∈ s, (f j).totalDegree ≤ d)
    (hh : ∀ j ∈ s, affineHeight (f j).coeff ≤ h) :
    affineHeight (∏ j ∈ s, f j).coeff ≤ s.card * (Nat.card ι * d + h) := by
  refine (affineHeight_mvCoeff_prod_le (fun j hj ↦ mul_nonneg (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (hd j hj))) (fun j hj ↦ card_support_exp (hd j hj))).trans ?_
  conv_rhs => rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun j hj ↦ add_le_add le_rfl (hh j hj))

/-! ## Determinants -/

section

variable [Fintype κ] [DecidableEq κ]

lemma cast_totalDegree_det_le {R : Type*} [CommRing R]
    {A : Matrix κ κ (MvPolynomial ι R)} {d : ℝ} (hd : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card κ * d := by
  rw [Matrix.det_apply]
  refine (Nat.cast_le.mpr (totalDegree_finsetSum ..)).trans ?_
  obtain ⟨σ, _, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun σ : Equiv.Perm κ ↦ totalDegree (σ.sign • ∏ i, A (σ i) i))
  rw [he]
  have hb := cast_totalDegree_prod_le (s := Finset.univ) (fun i _ ↦ hd (σ i) i)
  rcases Int.units_eq_one_or σ.sign with h | h <;> simpa [h] using hb

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
lemma Emb.abv_mvCoeff_det_le (v : Emb K) {A : Matrix κ κ (MvPolynomial ι K)} {c a : ℝ}
    (hc : ∀ i j, (A i j).support.card ≤ exp c)
    (ha : ∀ i j m, v.abv (coeff m (A i j)) ≤ exp a)
    (m : ι →₀ ℕ) :
    v.abv (coeff m A.det) ≤ exp
      (v.arch ((Fintype.card κ : ℝ) ^ 2) + Fintype.card κ * (v.arch c + a)) := by
  have hb : Fintype.card (Equiv.Perm κ) ≤ exp ((Fintype.card κ : ℝ)^2) := by
    rw [Fintype.card_perm, sq, exp_nat_mul]
    refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) _
  rw [Matrix.det_apply, coeff_sum_apply]
  refine v.abv_sum_le_of_card (by simpa using hb) fun σ _ ↦ ?_
  have hp := v.abv_mvCoeff_prod_le (s := Finset.univ)
    (fun j _ ↦ hc (σ j) j) (fun j _ ↦ ha (σ j) j) m
  rcases Int.units_eq_one_or σ.sign with h | h <;> simpa [h, v.abv.map_neg, mul_add] using hp

lemma mvSize_det [Finite ι] {A : Matrix κ κ (MvPolynomial ι K)} {x : τ → K}
    (hx : (Set.range x).Finite) {d : ℝ} (hd : 0 ≤ d)
    (hdA : ∀ i j, (A i j).totalDegree ≤ d)
    (hxA : ∀ i j m, coeff m (A i j) ∈ insert 0 (Set.range x)) :
    MvSize (Fintype.card κ * d) (jointDegree x)
      ((Fintype.card κ : ℝ)^2 + Fintype.card κ * (Nat.card ι * d + affineHeight x)) A.det := by
  refine ⟨cast_totalDegree_det_le hdA, Nat.cast_le.mpr (jointDegree_mono hx ?_), ?_⟩
  · let S := coeffsSubring ι (jointField x).toSubalgebra.toSubring
    change A.det ∈ S
    rw [Matrix.det_apply']
    refine S.sum_mem fun σ _ ↦ S.mul_mem (intCast_mem S _) (S.prod_mem ?_)
    intro j _ m
    rcases hxA (σ j) j m with h | ⟨k, h⟩
    · rw [h]; exact zero_mem _
    · rw [← h]; exact mem_jointField x k
  · refine ((Emb.budget_arch (sq_nonneg (Fintype.card κ : ℝ))).add
      (((Emb.budget_arch (mul_nonneg (Nat.cast_nonneg _) hd)).add
        (Emb.budget_logsAff hx)).mul (Nat.cast_nonneg _))).aff ?_
    intro v
    refine v.abv_mvCoeff_det_le (fun i j ↦ card_support_exp (hdA i j)) fun i j m ↦ ?_
    rcases hxA i j m with h | ⟨k, h⟩
    · rw [h, map_zero]; exact (exp_pos _).le
    · rw [← h]; exact v.abv_le_exp_logsAff hx k

end

/-! ## Individual bounds -/

lemma mvSize_individual [Finite ι] {d e N : ℕ} {b : ℝ}
    {f : MvPolynomial ι K}
    (hN : (d + 1) ^ Nat.card ι ≤ N)
    (hd : f.totalDegree ≤ d)
    (hb : ∀ i, (minpoly ℚ (coeff i f)).natDegree ≤ e ∧ height (coeff i f) ≤ b) :
    MvSize d (((e^N : ℕ) : ℝ)) (N * b) f := by
  classical
  have he : 1 ≤ e := le_trans (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)) (hb 0).1
  have hb' : 0 ≤ b := (height_nonneg _).trans (hb 0).2
  let x : f.support → K := fun i ↦ coeff i f
  have hx (i) : coeff i f ∈ insert 0 (Set.range x) := by
    by_cases hi : coeff i f = 0
    · exact .inl hi
    · exact .inr ⟨⟨i, mem_support_iff.mpr hi⟩, rfl⟩
  have hcard : Fintype.card f.support ≤ N := by
    cases nonempty_fintype ι
    refine le_trans ?_ hN
    rw [Fintype.card_coe, Nat.card_eq_fintype_card]
    exact f.card_support_le.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hd) _)
  refine ⟨Nat.cast_le.mpr hd, Nat.cast_le.mpr ?_, ?_⟩
  · refine (jointDegree_le_allow_zero (Set.finite_range x) hx).trans
      ((jointDegree_le_prod x).trans ?_)
    refine le_trans ?_ (Nat.pow_le_pow_right he hcard)
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ ↦ (hb i).1)
  · refine (affineHeight_le_allow_zero (Set.finite_range x) hx).trans
      ((affineHeight_le_sum x).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hb')
    rw [← Finset.card_univ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun i _ ↦ (hb i).2)

/-! ## Evaluation upper bounds -/

section

variable [Finite ι]

lemma norm_aeval_le {R S : Type*} [SeminormedCommRing R] [SeminormedCommRing S] [Algebra R S]
    (h : ∀ a, ‖algebraMap R S a‖ ≤ ‖a‖) (x : ι → S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d b : ℝ} {f : MvPolynomial ι R},
      f.totalDegree ≤ d → (∀ i, ‖coeff i f‖ ≤ exp b) →
        ‖aeval x f‖ ≤ exp (A * d + b) := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i ↦ ‖x i‖)).bddAbove
  let c := max B 0
  have hc : 0 ≤ c := le_max_right ..
  have hx (i) : ‖x i‖ ≤ exp c :=
    (hB (Set.mem_range_self i)).trans ((le_max_left ..).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp c)))
  refine ⟨Nat.card ι + c, by positivity, fun {d b f} hd hf ↦ ?_⟩
  refine (norm_eval₂Hom_le_pow h (one_le_exp hc) hx f).trans ?_
  rw [add_mul, add_right_comm (_ * d) _ b, exp_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [norm_eq_sum, exp_add]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ ↦ hf i)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_support_exp hd) (exp_pos _).le
  · rw [← exp_nat_mul, mul_comm c, exp_le_exp]
    exact mul_le_mul_of_nonneg_right hd hc

lemma norm_aeval_int_le {S : Type*} [NormedField S] (x : ι → S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d b : ℝ} {f : MvPolynomial ι ℤ},
      f.totalDegree ≤ d → (∀ i, ‖coeff i f‖ ≤ exp b) →
        ‖aeval x f‖ ≤ exp (A * d + b) :=
  norm_aeval_le (fun a ↦ by simpa using norm_zsmul_le a (1 : S)) x

lemma norm_aeval_qbar_le (x : ι → ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d e h : ℝ} {f : MvPolynomial ι qbar},
      MvSize d e h f → ‖aeval x f‖ ≤ exp (A * d + e * h) := by
  obtain ⟨A, hA, hb⟩ := norm_aeval_le (R := qbar) (S := ℂ) (fun _ ↦ le_rfl) x
  refine ⟨A, hA, fun {d e h f} hf ↦ hb hf.deg fun i ↦ ?_⟩
  refine le_trans (Emb.abv_le_affineHeight ⟨none, algebraMap qbar ℂ⟩
    (finiteRange_mvCoeff f) i) ?_
  exact exp_le_exp.mpr (mul_le_mul hf.extDeg hf.height (affineHeight_nonneg _)
    ((Nat.cast_nonneg _).trans hf.extDeg))

end

/-! ## Integer coefficients -/

structure IntMvSize (d h : ℝ) (f : MvPolynomial ι ℤ) : Prop where
  deg : f.totalDegree ≤ d
  coeff (i) : ‖MvPolynomial.coeff i f‖ ≤ exp h

namespace IntMvSize

lemma mono {d h d' h' : ℝ} {f : MvPolynomial ι ℤ}
    (hf : IntMvSize d h f) (hd : d ≤ d') (hh : h ≤ h') : IntMvSize d' h' f :=
  ⟨hf.deg.trans hd, fun i ↦ (hf.coeff i).trans (exp_le_exp.mpr hh)⟩

lemma optionCoeff {d h : ℝ} {f : MvPolynomial (Option ι) ℤ}
    (hf : IntMvSize d h f) (j : ℕ) :
    IntMvSize d h ((optionEquivLeft ℤ ι f).coeff j) := by
  refine ⟨(Nat.cast_le.mpr (totalDegree_coeff_optionEquivLeft_le ..)).trans hf.deg, fun i ↦ ?_⟩
  change ‖AddMonoidAlgebra.coeff ((optionEquivLeft ℤ ι f).coeff j) i‖ ≤ _
  rw [optionEquivLeft_coeff_coeff]
  exact hf.coeff _

lemma mvSize (K : Type*) [Field K] [CharZero K] {d h : ℝ} {f : MvPolynomial ι ℤ}
    (hf : IntMvSize d h f) (hh : 0 ≤ h) :
    MvSize d 1 h (map (Int.castRingHom K) f) := by
  constructor
  · rw [totalDegree_map_of_injective (σ := Int.castRingHom K) Int.cast_injective]
    exact hf.deg
  · simp_rw [coeff_map, Int.coe_castRingHom, jointDegree_intCast]
    exact (Nat.cast_one).le
  · simp_rw [coeff_map]
    exact affineHeight_intCast_le K hh hf.coeff

end IntMvSize

/-- Clear denominators with no increase in affine size. -/
lemma intMvSize_clear {f : MvPolynomial ι ℚ} {d h : ℝ}
    (hd : f.totalDegree ≤ d) (hh : affineHeight f.coeff ≤ h) :
    ∃ D : ℕ, 0 < D ∧ D ≤ exp h ∧
      ∃ g : MvPolynomial ι ℤ, IntMvSize d h g ∧ map (Int.castRingHom ℚ) g = C (D : ℚ) * f := by
  have hf := finiteRange_mvCoeff f
  rw [affineHeight_eq hf, Module.finrank_self, Nat.cast_one, div_one] at hh
  obtain ⟨D, hD, hb, hi⟩ := Place.exists_denominator' (finiteRange_option hf 1)
    (fun v ↦ v.one_le_abvMax_elim hf)
  let w : NumberField.InfinitePlace ℚ := Classical.ofNonempty
  have hb' := (hb w).trans (exp_le_exp.mpr hh)
  have hm : C (D : ℚ) * f ∈ (map (Int.castRingHom ℚ)).range := by
    rw [range_map_eq_coeffsSubring]
    intro i
    rw [coeff_C_mul_apply]
    exact IsIntegrallyClosed.isIntegral_iff.mp (hi (some i))
  obtain ⟨g, hg⟩ := hm
  refine ⟨D, hD, (le_mul_of_one_le_right (Nat.cast_nonneg _)
      ((Place.inf w).one_le_abvMax_elim hf)).trans hb', g, ⟨?_, fun i ↦ ?_⟩, hg⟩
  · rw [← totalDegree_map_of_injective (σ := Int.castRingHom ℚ) Int.cast_injective g, hg]
    refine (Nat.cast_le.mpr (totalDegree_mul ..)).trans ?_
    rwa [totalDegree_C, zero_add]
  · have he : ((coeff i g : ℤ) : ℚ) = D * coeff i f := by
      change Int.castRingHom ℚ (coeff i g) = _
      rw [← coeff_map_apply, hg, coeff_C_mul_apply]
    rw [← w.map_intCast, he, map_mul, w.map_natCast]
    have hb'' := (Place.inf w).le_abvMax (finiteRange_option hf 1) (some i)
    rw [Place.abv_inf] at hb''
    exact (mul_le_mul_of_nonneg_left hb'' (Nat.cast_nonneg _)).trans hb'

end OAI.NumberTheory.Transcendence.Arith

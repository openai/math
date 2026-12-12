module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Plan
public import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Height
public import OAI.NumberTheory.Transcendence.Arith.Exponent.Basic
import OAI.NumberTheory.Transcendence.Arith.Exponent.First
import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Root
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Exponent results and the real polynomial law

Packages tools for working with the minimum and exponent conclusions of
`Approx.Defs`. Reduces real polynomial approximation (`RealLaw`) to
the list law. Also records elementary results on Koksma exponents, in
particular the lower bound on algebraic approximation from a lower bound
on polynomial approximation. Finally works out multivariate consequences
of the list law (real exponents) and the algebraic-extension result
(complex lower bounds).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

open Filter Module Polynomial Arith

variable {α : Type} {P : α → Prop} {h e : α → ℝ} {w : ℝ} {d : ℕ}

lemma minResult (hf : FiniteLevels P h) (ha : HasMinAsymptotic P h e w) :
    MinResult P h e w where
  finite := hf
  asymptotic := ha
  ordinary := ha.ordinary hf
  uniform := ha.uniform
  ordinaryWeak := by rw [← ordinaryExponent_eq_weak hf]; exact ha.ordinary hf
  uniformWeak := by rw [← uniformExponent_eq_weak]; exact ha.uniform

/-- Transfer via a surjective parametrization. -/
lemma MinResult.image {β : Type} {Q : β → Prop} {h' e' : β → ℝ}
    (ha : MinResult P h e w) (f : α → β)
    (hf : ∀ x, P x → Q (f x) ∧ h' (f x) = h x ∧ e' (f x) = e x)
    (hs : ∀ y, Q y → ∃ x, P x ∧ f x = y) :
    MinResult Q h' e' w := by
  apply minResult
  · refine FiniteLevels.of_image ha.finite f (fun y hy ↦ ?_)
    obtain ⟨x,hx,rfl⟩ := hs y hy
    exact ⟨x,hx,(hf x hx).2.1.ge,rfl⟩
  · apply ha.asymptotic.transfer
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := hs y hy
      exact ⟨x,hx,(hf x hx).2.1.ge,(hf x hx).2.2.ge⟩
    · intro x hx
      obtain ⟨hq,hf,he⟩ := hf x hx
      exact ⟨_,hq,hf.le,he.le⟩

lemma polynomialApprox {z : ℂ} (ht : Transcendental ℚ z) (hw : 0 < w)
    (ha : HasMinAsymptotic (fun f : ℤ[X] ↦ f ≠ 0 ∧ f.natDegree ≤ d)
      supNorm (fun f ↦ ‖aeval z f‖) w) :
    PolynomialApprox z d w := by
  have hlevels := mahler_levels z d
  rw [mahlerCandidate_transcendental ht] at hlevels
  have hm := mahler_of_asymptotic (z := z) (d := d) hw
    (by rw [mahlerCandidate_transcendental ht]; exact ha)
  exact ⟨minResult hlevels ha,hm.1,hm.2⟩

theorem DirichletLaw.assemblyStep : DirichletLaw :=
  fun x ht d ↦ ⟨dirichlet_bound x d,dirichlet_le_mahler ht⟩

/-! ## Koksma exponents -/

section

variable {K : Type} [NormedField K] [CharZero K] {S : Set K}

lemma bounded_finiteLevels (hdeg : S ⊆ boundedDegree K d) :
    FiniteLevels (· ∈ S) naiveHeight :=
  fun H ↦ (finite_naiveHeight_le d H).subset fun _ ⟨ha,haH⟩ ↦
    ⟨(hdeg ha).1, (hdeg ha).2, haH⟩

private lemma koksma_pred {a x : K} (hp : 0 < naiveHeight a) (w : ℝ) :
    naiveHeight a * dist x a ≤ naiveHeight a ^ (-w) ↔
      dist x a ≤ naiveHeight a ^ (-1 - w) := by
  rw [show -1-w = -w-1 by ring, Real.rpow_sub hp, Real.rpow_one, le_div_iff₀' hp]

private lemma ordinary_koksma (x : K) (hp : ∀ a ∈ S, 0 < naiveHeight a)
    (hne : ∀ a ∈ S, a ≠ x) :
    ordinaryExponentWeak (· ∈ S) naiveHeight (fun a ↦ naiveHeight a * dist x a) = koksma x S := by
  unfold ordinaryExponentWeak koksma
  apply iSup_congr
  intro w
  have he : {a | a ∈ S ∧ naiveHeight a * dist x a ≤ naiveHeight a ^ (-w)} =
      {a | a ∈ S ∧ a ≠ x ∧ dist x a ≤ naiveHeight a ^ (-1 - w)} := by
    ext a
    apply and_congr_right
    intro ha
    rw [koksma_pred (hp a ha)]
    exact (and_iff_right (hne a ha)).symm
  rw [he]

private lemma uniform_koksma (x : K) (hp : ∀ a ∈ S, 0 < naiveHeight a)
    (hne : ∀ a ∈ S, a ≠ x) :
    uniformExponentWeak (· ∈ S) naiveHeight (fun a ↦ naiveHeight a * dist x a) =
      koksmaUniform x S := by
  unfold uniformExponentWeak koksmaUniform
  apply iSup_congr
  intro w
  have he :
      (fun H : ℝ ↦ ∃ a ∈ S, naiveHeight a ≤ H ∧ naiveHeight a * dist x a ≤ H ^ (-w)) =
      (fun H : ℝ ↦ ∃ a ∈ S, a ≠ x ∧ naiveHeight a ≤ H ∧
        dist x a ≤ (naiveHeight a)⁻¹ * H ^ (-w)) := by
    ext H
    refine exists_congr fun a ↦ and_congr_right fun ha ↦ ?_
    rw [le_inv_mul_iff₀ (hp a ha)]
    exact (and_iff_right (hne a ha)).symm
  rw [he]

theorem nearest (x : K) (hdeg : S ⊆ boundedDegree K d) (hw : 0 < w)
    (ha : HasMinAsymptotic (· ∈ S) naiveHeight (dist x) (1+w)) :
    Nearest x S w := by
  have hf := bounded_finiteLevels hdeg
  have hp : ∀ a ∈ S, 1 ≤ naiveHeight a := fun _ ha ↦ one_le_naiveHeight (hdeg ha).1
  have hp' : ∀ a ∈ S, 0 < naiveHeight a := fun _ ha ↦ zero_lt_one.trans_le (hp _ ha)
  have hne : ∀ a ∈ S, a ≠ x := fun _ h ↦ Ne.symm (dist_pos.mp <| ha.lower.error_pos h)
  have hr := minResult hf (ha.mul_height hp hw.le)
  exact ⟨hf, ha, (ordinary_koksma x hp' hne).symm.trans (hr.ordinaryWeak hw),
    (uniform_koksma x hp' hne).symm.trans hr.uniformWeak⟩

theorem nearest_between {weak strong : Set K} (x : K)
    (hdeg : weak ⊆ boundedDegree K d) (hw : 0 < w)
    (hl : MinLower (· ∈ weak) naiveHeight (dist x) (1+w))
    (hu : MinUpper (· ∈ strong) naiveHeight (dist x) (1+w))
    (hwk : S ⊆ weak) (hst : strong ⊆ S) :
    Nearest x S w :=
  nearest x (hwk.trans hdeg) hw
    ((hl.transfer (fun _ ha ↦ ⟨_,hwk ha,le_rfl,le_rfl⟩)).asymptotic
      (hu.transfer (fun _ ha ↦ ⟨_,hst ha,le_rfl,le_rfl⟩)))

end

section

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [NormSMulClass ℤ K] [CompleteSpace K]

private theorem minpoly_eval (x : K) (d : ℕ) :
    ∃ C > (0:ℝ), ∀ a ∈ boundedDegree K d,
      ‖aeval x (primitiveMinpoly a)‖ ≤ C * naiveHeight a * dist x a := by
  obtain ⟨A⟩ := nonempty_rootConstant d x
  refine ⟨2*A.c, mul_pos (by norm_num) A.pos, ?_⟩
  rintro a ⟨ha,hd⟩
  rw [naiveHeight, ← supNorm_map_int (R := K), aeval_def, ← eval_map]
  apply A.eval_le
  · rwa [natDegree_map_int, primitiveMinpoly_natDegree ha]
  · exact Or.inr ⟨a,le_rfl, by rw [eval_map, ← aeval_def]; exact aeval_primitiveMinpoly ha⟩

/-- Lower bound on nearest-algebraic distance from lower bound on values. -/
theorem distance_lower {x : K}
    (hl : MinLower (fun f : ℤ[X] ↦ f ≠ 0 ∧ f.natDegree ≤ d)
      supNorm (fun f ↦ ‖aeval x f‖) w) :
    MinLower (· ∈ boundedDegree K d) naiveHeight (dist x) (1+w) := by
  obtain ⟨C,hC,h⟩ := minpoly_eval x d
  apply MinLower.of_const
  intro v hv
  refine ⟨C⁻¹,inv_pos.mpr hC, ?_⟩
  filter_upwards [hl (v-1) (by linarith), eventually_gt_atTop 0] with H hH hp a ha haH
  have lo := hH (primitiveMinpoly a) ⟨primitiveMinpoly_ne_zero ha.1,
    (primitiveMinpoly_natDegree ha.1).trans_le ha.2⟩ haH
  have h1 : H ^ (-(v-1)) ≤ C * H * dist x a :=
    lo.trans ((h a ha).trans (by gcongr))
  rw [show -(v-1) = -v+1 by ring, Real.rpow_add hp, Real.rpow_one, mul_right_comm C,
    mul_le_mul_iff_left₀ hp] at h1
  exact (inv_mul_le_iff₀ hC).mpr h1

private lemma koksma_le_poly (x : K) (d : ℕ) :
    koksma x (boundedDegree K d) ≤
      ordinaryExponent (fun f : ℤ[X] ↦ f ≠ 0 ∧ f.natDegree ≤ d)
        supNorm (fun f ↦ ‖aeval x f‖) := by
  obtain ⟨C,hC,h⟩ := minpoly_eval x d
  refine iSup₂_le fun v hv ↦ le_ordinaryExponent_of_arbitrarily ⟨C, fun B ↦ ?_⟩
  have hf := bounded_finiteLevels (Set.Subset.refl (boundedDegree K d))
  obtain ⟨a,ha,⟨_,he⟩,hB⟩ := hf.exists_tall hv B
  have hp := zero_lt_one.trans_le (one_le_naiveHeight ha.1)
  refine ⟨_,⟨primitiveMinpoly_ne_zero ha.1,(primitiveMinpoly_natDegree ha.1).trans_le ha.2⟩,
    hB,(h a ha).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((koksma_pred hp v).mpr he) hC.le

end

lemma transcendental_complex {x : ℝ} (ht : Transcendental ℚ x) :
    Transcendental ℚ (x : ℂ) :=
  mt (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp ht

theorem KoksmaLe.assemblyStep : KoksmaLe where
  complex x ht d := by
    change _ ≤ ordinaryExponent (mahlerCandidate x d) _ _
    rw [mahlerCandidate_transcendental ht]
    exact koksma_le_poly x d
  real x ht d := by
    change _ ≤ ordinaryExponent (mahlerCandidate x d) _ (mahlerError x)
    rw [mahlerCandidate_transcendental (transcendental_complex ht), mahlerError_real]
    exact koksma_le_poly x d

/-! ## Rational rank -/

section

variable {ι κ K : Type} [Field K] [CharZero K]

lemma rationalRank_independent [Fintype ι] {y : ι → K} (h : LinearIndependent ℚ y) :
    rationalRank y = Fintype.card ι :=
  finrank_span_eq_card h

lemma rationalRank_le [Fintype ι] (y : ι → K) :
    rationalRank y ≤ Fintype.card ι :=
  finrank_range_le_card y

lemma rationalRank_le_of_range [Finite κ] {y : ι → K} {z : κ → K}
    (h : Set.range y ⊆ Set.range z) :
    rationalRank y ≤ rationalRank z := by
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range z)
  exact Submodule.finrank_mono (Submodule.span_mono h)

def powers (x : K) (d : ℕ) (i : Fin (d+1)) := x ^ (i : ℕ)

lemma powers_ne (x : K) (d : ℕ) : powers x d ≠ 0 :=
  fun h ↦ one_ne_zero (α := K) (by simpa [powers] using congrFun h 0)

lemma powers_mono (x : K) : Monotone (fun d ↦ rationalRank (powers x d)) := by
  intro d e h
  refine rationalRank_le_of_range ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i, by omega⟩,rfl⟩

lemma powers_independent {x : K} (ht : Transcendental ℚ x) (d : ℕ) :
    LinearIndependent ℚ (powers x d) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h : ofVec g = 0 := transcendental_iff_injective.mp ht (by
    rw [aeval_ofVec, map_zero]
    simpa only [Algebra.smul_def, powers] using hg)
  rw [ofVec_eq_zero] at h
  exact fun i ↦ congrFun h i

lemma powers_transcendental {x : K} (ht : Transcendental ℚ x) (d : ℕ) :
    rationalRank (powers x d) = d+1 := by
  rw [rationalRank_independent (powers_independent ht d), Fintype.card_fin]

open scoped IntermediateField in
lemma powers_algebraic {x : K} (hx : IsAlgebraic ℚ x) (d : ℕ) :
    rationalRank (powers x d) = min (minpoly ℚ x).natDegree (d+1) := by
  apply le_antisymm
  · apply le_min _ ((rationalRank_le _).trans (Fintype.card_fin _).le)
    rw [← IntermediateField.adjoin.finrank hx.isIntegral]
    let L := ℚ⟮x⟯
    have : FiniteDimensional ℚ L.toSubmodule :=
      IntermediateField.adjoin.finiteDimensional hx.isIntegral
    have hs : Submodule.span ℚ (Set.range (powers x d)) ≤ L.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change x ^ (i : ℕ) ∈ L
      exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ x) _
    exact Submodule.finrank_mono hs
  · let n := min (minpoly ℚ x).natDegree (d+1)
    let v (i : Fin n) := x ^ (i : ℕ)
    have hv : LinearIndependent ℚ v :=
      (linearIndependent_pow (K := ℚ) x).comp (Fin.castLE (min_le_left ..))
        (fun _ _ he ↦ Fin.ext (congr_arg (@Fin.val (minpoly ℚ x).natDegree) he))
    have hr : rationalRank v = n := by rw [rationalRank_independent hv, Fintype.card_fin]
    refine hr.ge.trans (rationalRank_le_of_range ?_)
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.castLE (min_le_right ..) i,rfl⟩

lemma powers_irrational {x : ℝ} (hi : Irrational x) : rationalRank (powers x 1) = 2 := by
  have h : LinearIndependent ℚ (powers x 1) := by
    rw [linearIndependent_fin2]
    simp [powers, hi.ne_zero, Rat.smul_def]
    intro a ha
    apply hi.ne_rat a⁻¹
    rw [Rat.cast_inv]
    exact eq_inv_of_mul_eq_one_right ha
  rw [rationalRank_independent h, Fintype.card_fin]

lemma powers_pos {x : ℝ} (hi : Irrational x) (hd : 1 ≤ d) :
    0 < (rationalRank (powers x d) : ℝ) - 1 := by
  have h := powers_mono x hd
  dsimp only at h
  rw [powers_irrational hi] at h
  have : (2 : ℝ) ≤ rationalRank (powers x d) := by exact_mod_cast h
  linarith

omit [CharZero K] in
lemma combination_powers (x : K) (v : Vec d ℤ) :
    combination (powers x d) v = aeval x (ofVec v) := by
  rw [aeval_ofVec]; rfl

end

/-! ## Real polynomial law -/

namespace ListLaw

variable {E : IntermediateField ℚ ℝ} (law : ListLaw E) {x : ℝ}
include law

lemma powers_result (hx : x ∈ E) (d : ℕ) :
    MinResult (fun f : ℤ[X] ↦ aeval x f ≠ 0 ∧ f.natDegree ≤ d)
      supNorm (fun f ↦ |aeval x f|) (rationalRank (powers x d) - 1) := by
  have h := law.linear (powers x d) (powers_ne _ _) (fun _ ↦ pow_mem hx _)
  apply MinResult.image h ofVec
  · intro v hv
    rw [combination_powers] at hv ⊢
    exact ⟨⟨hv, natDegree_ofVec_le v⟩, supNorm_ofVec v, rfl⟩
  · rintro f ⟨hx,hd⟩
    exact ⟨toFn _ f, by rwa [combination_powers, ofVec_toFn hd], ofVec_toFn hd⟩

private lemma poly_asymptotic (hx : x ∈ E) (d : ℕ) :
    HasMinAsymptotic (mahlerCandidate x d) supNorm (mahlerError x)
      (rationalRank (powers x d) - 1) := by
  rw [mahlerCandidate_real, mahlerError_real]
  exact (law.powers_result hx d).asymptotic

lemma mahler (hx : x ∈ E) (hi : Irrational x) (hd : 1 ≤ d) :
    let v : ℝ := rationalRank (powers x d) - 1
    mahlerExponent x d = v ∧ mahlerUniformExponent x d = v :=
  mahler_of_asymptotic (powers_pos hi hd) (law.poly_asymptotic hx d)

lemma irrExp (hx : x ∈ E) (hi : Irrational x) : irrationalityExponent x = 2 := by
  rw [irrationalityExponent_eq_one_add, (law.mahler hx hi le_rfl).1, powers_irrational hi]
  norm_num

lemma poly (hx : x ∈ E) (ht : Transcendental ℚ x) (hd : 1 ≤ d) :
    PolynomialApprox x d d := by
  apply polynomialApprox (transcendental_complex ht) (Nat.cast_pos.mpr hd)
  have ha := law.poly_asymptotic hx d
  rw [mahlerCandidate_transcendental (transcendental_complex ht),
    powers_transcendental ht, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at ha
  exact ha

lemma headline (hx : x ∈ E) (ht : Transcendental ℚ x) : Headline x := by
  have hp := fun d ↦ law.poly (d := d) hx ht
  have hm : mahlerType x = 1 := mahlerType_eq_one_of_forall
    (fun d hd ↦ by simpa using (hp d hd).ordinary)
  refine ⟨ht,hp,?_,hm,law.irrExp hx ht.irrational,?_⟩
  · rw [IsSNumber, hm]; exact ⟨one_pos, EReal.coe_lt_top 1⟩
  intro d hd
  apply law.simultaneous _ (fun _ ↦ pow_mem hx _) d hd
  rw [← powers_transcendental ht d, rationalRank, rationalRank]
  apply congrArg (fun s ↦ finrank ℚ (Submodule.span ℚ s))
  apply Set.Subset.antisymm
  · rintro _ ⟨(_|i),rfl⟩
    · exact ⟨0, by simp [powers]⟩
    · exact ⟨i.succ,rfl⟩
  · rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact ⟨none, by simp [powers]⟩
    | succ i => exact ⟨some i,rfl⟩

end ListLaw

theorem RealCore.assemblyStep : RealCore :=
  fun _ law ↦ ⟨fun _ ↦ law.headline, fun _ ↦ law.irrExp⟩

theorem RealAlgebraicCore.assemblyStep : RealAlgebraicCore := by
  intro E law hmem x hi ha d hd
  dsimp only
  rw [← Nat.cast_add_one, ← Nat.cast_min, ← powers_algebraic ha]
  exact ⟨law.powers_result (hmem x ha) _, law.mahler (hmem x ha) hi hd⟩

/-! ## Multivariate polynomial approximation -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

open Arith MvPolynomial

namespace MV

section

variable (ι : Type*) [Finite ι]

def supportLE (d : ℕ) : Finset (ι →₀ ℕ) := (Finsupp.finite_of_degree_le d).toFinset

lemma mem_supportLE {d : ℕ} {m : ι →₀ ℕ} :
    m ∈ supportLE ι d ↔ m.degree ≤ d :=
  Set.Finite.mem_toFinset _

lemma supportLE_nonempty (d : ℕ) : (supportLE ι d).Nonempty :=
  ⟨0, (mem_supportLE _).mpr (by simp)⟩

lemma totalDegree_le {R : Type} [CommSemiring R] (f : MvPolynomial ι R) (d : ℕ) :
    f.totalDegree ≤ d ↔ f.support ⊆ supportLE ι d := by
  rw [totalDegree, Finset.sup_le_iff]
  exact ⟨fun h _ hm ↦ (mem_supportLE _).mpr (h _ hm),
    fun h _ hm ↦ (mem_supportLE _).mp (h hm)⟩

end

theorem supportLE_card (ι : Type*) [Fintype ι] (d : ℕ) :
    (supportLE ι d).card = (Fintype.card ι + d).choose d := by
  classical
  induction d with
  | zero =>
    have : supportLE ι 0 = {0} := by ext; simp [mem_supportLE, Finsupp.degree_eq_zero_iff]
    simp [this]
  | succ d ih =>
    have ha (m : ι →₀ ℕ) :
        m ∈ Finset.univ.finsuppAntidiag d.succ ↔ m.degree = d.succ := by
      have h : m.degree = ∑ i, m i :=
        Finset.sum_subset (Finset.subset_univ m.support) fun _ _ hi ↦
          not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)
      simp [Finset.mem_finsuppAntidiag,h]
    have he : supportLE ι d.succ =
        supportLE ι d ∪ Finset.univ.finsuppAntidiag d.succ := by
      ext; rw [mem_supportLE, Finset.mem_union, mem_supportLE, ha]
      omega
    rw [he, Finset.card_union_of_disjoint]
    · rw [ih, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
        Nat.add_succ, Nat.choose_succ_succ, Nat.succ_sub_one]
    · rw [Finset.disjoint_left]
      intro m hm hm'
      rw [mem_supportLE] at hm
      rw [ha] at hm'
      omega

variable {ι K : Type} {S : Finset (ι →₀ ℕ)}

section
variable {R : Type} [CommSemiring R]

def poly (x : S → R) : MvPolynomial ι R :=
  ∑ m, monomial m.val (x m)

lemma coeff_poly (x : S → R) (m : S) :
    coeff m.val (poly x) = x m := by
  classical
  rw [poly, coeff_sum_apply, Finset.sum_eq_single m]
  · rw [coeff_monomial_apply, ite_eq_left rfl]
  · intro n _ h
    rw [coeff_monomial_apply, ite_eq_right (fun e ↦ h (Subtype.ext e))]
  · simp

lemma coeff_poly_zero (x : S → R) {m : ι →₀ ℕ} (h : m ∉ S) :
    coeff m (poly x) = 0 := by
  classical
  rw [poly, coeff_sum_apply]
  exact Finset.sum_eq_zero fun n _ ↦ by
    rw [coeff_monomial_apply, ite_eq_right (fun e : n.val = m ↦ h (e ▸ n.property))]

lemma support_poly (x : S → R) : (poly x).support ⊆ S :=
  fun _ hm ↦ of_not_not fun h ↦ mem_support_iff.mp hm (coeff_poly_zero x h)

lemma exists_poly {f : MvPolynomial ι R} (h : f.support ⊆ S) :
    ∃ x : S → R, poly x = f := by
  refine ⟨fun m ↦ coeff m.val f, ?_⟩
  ext m
  by_cases hm : m ∈ S
  · exact coeff_poly _ (⟨m,hm⟩ : S)
  · change coeff m (poly fun j => coeff j.val f) = coeff m f
    rw [coeff_poly_zero _ hm]
    exact (not_ne_iff.mp fun hc ↦ hm (h (mem_support_iff.mpr hc))).symm

lemma eval_poly [Field K] [Algebra R K] (y : ι → K) (x : S → R) :
    aeval y (poly x) = ∑ m, x m • monomialValues S y m := by
  simp [poly, aeval_monomial, Algebra.smul_def, monomialValues]

end

lemma greatest_height (f : MvPolynomial ι ℤ) :
    IsGreatest (Set.range fun i ↦ ‖coeff i f‖) (mvHeight f) := by
  classical
  obtain ⟨m,-,hm⟩ := Finset.exists_max_image (insert 0 f.support) (fun i ↦ ‖coeff i f‖)
    (Finset.insert_nonempty ..)
  have h : IsGreatest (Set.range fun i ↦ ‖coeff i f‖) ‖coeff m f‖ := by
    refine ⟨⟨m,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    by_cases hi : coeff i f = 0
    · dsimp only; rw [hi, norm_zero]; exact norm_nonneg _
    exact hm i (Finset.mem_insert_of_mem (mem_support_iff.mpr hi))
  rwa [mvHeight, iSup, h.csSup_eq]

lemma height_poly (x : S → ℤ) : mvHeight (poly x) = ‖x‖ := by
  obtain ⟨⟨i,hi⟩,hu⟩ := greatest_height (poly x)
  have h (m : S) : ‖x m‖ ≤ mvHeight (poly x) := by
    rw [← coeff_poly x m]; exact hu ⟨_,rfl⟩
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (hi ▸ norm_nonneg _)).mpr h)
  rw [← hi]
  by_cases hm : i ∈ S
  · exact (congr_arg norm (coeff_poly x ⟨i,hm⟩)).trans_le (norm_le_pi_norm ..)
  · dsimp only; rw [coeff_poly_zero _ hm, norm_zero]; exact norm_nonneg _

variable [Field K] {y : ι → K}

lemma eval_combination (x : S → ℤ) :
    aeval y (poly x) = combination (monomialValues S y) x := by
  simp [eval_poly, combination, zsmul_eq_mul]

variable [CharZero K]

lemma independent (hy : AlgebraicIndependent ℚ y) :
    LinearIndependent ℚ (monomialValues S y) := by
  rw [Fintype.linearIndependent_iff]
  intro x h m
  have he : poly x = 0 :=
    algebraicIndependent_iff_injective_aeval.mp hy (by rw [eval_poly,h,map_zero])
  rw [← coeff_poly x m, he, coeff_zero_apply]

lemma eval_ne (hy : AlgebraicIndependent ℚ y) (f : MvPolynomial ι ℤ) :
    aeval y f ≠ 0 ↔ f ≠ 0 := by
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h,map_zero]⟩
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  apply algebraicIndependent_iff_injective_aeval.mp hy
  rw [aeval_map_algebraMap, h, aeval_map_algebraMap, map_zero]

lemma values_mem {E : IntermediateField ℚ K} (h : ∀ i, y i ∈ E) (m : S) :
    monomialValues S y m ∈ E :=
  prod_mem (fun i _ ↦ pow_mem (h i) _)

end MV

variable {ι : Type}

open MV

namespace ListLaw

variable {E : IntermediateField ℚ ℝ} (law : ListLaw E)
include law

lemma supported (S : Finset (ι →₀ ℕ)) (y : ι → ℝ)
    (hmem : ∀ i, y i ∈ E) (hy : monomialValues S y ≠ 0) :
    MinResult (fun f ↦ f.support ⊆ S ∧ aeval y f ≠ 0)
      mvHeight (fun f ↦ |aeval y f|) (rationalRank (monomialValues S y) - 1) := by
  apply MinResult.image (law.linear _ hy (values_mem hmem)) MV.poly
  · intro x hx
    rw [eval_combination, height_poly]
    exact ⟨⟨support_poly _,hx⟩,rfl,rfl⟩
  · rintro f ⟨hf,hne⟩
    obtain ⟨x,rfl⟩ := exists_poly hf
    rw [eval_combination] at hne
    exact ⟨x,hne,rfl⟩

lemma independentSupported (S : Finset (ι →₀ ℕ)) (hS : S.Nonempty)
    (y : ι → ℝ) (hy : AlgebraicIndependent ℚ y) (hmem : ∀ i, y i ∈ E) :
    MinResult (fun f ↦ f ≠ 0 ∧ f.support ⊆ S)
      mvHeight (fun f ↦ |aeval y f|) (S.card - (1 : ℝ)) := by
  have hi := MV.independent (S := S) hy
  obtain ⟨m,hm⟩ := hS
  have h := law.supported S y hmem (fun e ↦ hi.ne_zero ⟨m,hm⟩ (congrFun e _))
  simpa only [eval_ne hy, and_comm, rationalRank_independent hi, Fintype.card_coe] using h

end ListLaw

theorem MVCore.assemblyStep : MVCore := by
  intro E law
  refine ⟨greatest_height,law.supported,?_,law.independentSupported⟩
  intro ι inst y hy hmem d
  simpa only [← totalDegree_le, supportLE_card] using
    law.independentSupported _ (supportLE_nonempty ι d) y hy hmem

namespace ExtensionLaw

variable {E : IntermediateField ℚ ℂ} (law : ExtensionLaw E)
include law

lemma list_independent [Fintype ι] [Nonempty ι] (y : ι → ℂ)
    (hy : LinearIndependent ℚ y) (hmem : ∀ i, y i ∈ E) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ x : ι → ℤ, combination y x ≠ 0 →
      C * ‖x‖ ^ (1 - (Fintype.card ι : ℝ) - ε) ≤ ‖combination y x‖ := by
  inhabit ι
  let u := fun i ↦ y i / y default
  have ha : ∀ i, IsAlgebraic E (y i) := fun i ↦
    isAlgebraic_algebraMap (A := ℂ) (⟨y i,hmem i⟩ : E)
  obtain ⟨hp,hk,h⟩ := law.linear y default ha (hy.ne_zero _)
  have he : Module.finrank E (IntermediateField.adjoin E (Set.range u)) = 1 := by
    apply IntermediateField.finrank_adjoin_eq_one_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact (⊥ : IntermediateField E ℂ).algebraMap_mem ⟨u i,div_mem (hmem i) (hmem _)⟩
  unfold u at he
  rw [he] at hk h
  rw [hk.antisymm hp, Nat.cast_one, one_mul, div_one, rationalRank_independent hy] at h
  exact h ε hε

end ExtensionLaw

theorem ComplexMVCore.assemblyStep : ComplexMVCore := by
  intro E law ι inst y hy hmem d ε hε
  have : Nonempty (supportLE ι d) := (supportLE_nonempty ι d).to_subtype
  obtain ⟨C,hC,h⟩ := law.list_independent (monomialValues (supportLE ι d) y)
    (MV.independent hy) (values_mem hmem) ε hε
  refine ⟨C,hC,fun f hf hd ↦ ?_⟩
  obtain ⟨x,rfl⟩ := exists_poly ((totalDegree_le _ f d).mp hd)
  rw [Fintype.card_coe, supportLE_card] at h
  rw [height_poly, eval_combination]
  apply h
  rw [← eval_combination, eval_ne hy]
  exact hf

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx

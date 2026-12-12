module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.Concentration
public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Sampling
import OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds.Perron
import OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds.LinearForms
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Height
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum
import OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.Tower


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds

open MvPolynomial MahlerSampling
open OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly (totalDegree_map_le)

variable {ι : Type}

/-- Graph of the map, over any ring. -/
@[expose] public def Graph (t : MapConcentration.Tree ι) {R : Type} [CommRing R] (x y : ι → R) : Prop :=
  IsUnit (aeval x (t.f none)) ∧
  ∀ i, aeval x (t.f (some i)) = y i * aeval x (t.f none)

public lemma Graph.map {t : MapConcentration.Tree ι} {R S : Type} [CommRing R] [CommRing S] {x y : ι → R}
    (h : Graph t x y) (σ : R →+* S) : Graph t (σ ∘ x) (σ ∘ y) := by
  have e (p : MvPolynomial ι ℤ) : aeval (σ ∘ x) p = σ (aeval x p) :=
    (comp_aeval_apply x σ.toIntAlgHom _).symm
  exact ⟨(e _).symm ▸ h.1.map σ, fun i => by rw [e, e, h.2, map_mul]; rfl⟩

variable [Fintype ι]

/-! Eliminant construction.

The input polynomials for Perron are given by the rational map

`(x, b) ↦ ((− x · b, b), f(x))`.

First block (dual variables): stay cheap/probe a hyperplane.
Second block (targets of the MapConcentration tree): each coordinate costs
a constant times D.

Thus there is a relation P(b₀, b, y) with cost a constant
times D^n. This uses the rectangular box in Perron — capturing
the fact that we pay order D only n times. -/

local notation "Bundle" => MvPolynomial (Option ι ⊕ ι) ℤ

/-- Eliminant condition: vanishes on y and linear test hyperplane
for every point of the graph. -/
def Relation (t : MapConcentration.Tree ι) (P : Bundle) : Prop :=
  ∀ (R : Type) [CommRing R] (x y : ι → R), Graph t x y →
    ∀ b : Option ι → R, b none + ∑ i, x i * b (some i) = 0 →
    aeval (Sum.elim b y) P = 0

open scoped MvPolynomialNorm in
lemma elimination (A : ℝ) :
    ∃ c : ℕ, 0 < c ∧
      ∀ (t : MapConcentration.Tree ι), t.Light A →
        ∃ P : Bundle, P ≠ 0 ∧
          Ticket P (c * t.D ^ Fintype.card ι) ∧ Relation t P := by
  obtain ⟨c, hc, h⟩ := perron
    (σ := Option ι ⊕ ι) (τ := ι ⊕ ι) (by simp; omega)
  let n := Fintype.card ι
  obtain ⟨m, hm⟩ := exists_nat_gt (max (A + n) (2 + n))
  have hm₁ : A + n ≤ m := le_trans (le_max_left ..) hm.le
  have hm₂ : 2 + n ≤ m := by exact_mod_cast le_trans (le_max_right ..) hm.le
  have mpos : 0 < m := by omega
  refine ⟨c * (m ^ (n + 1) * m ^ n), by positivity, ?_⟩
  intro t ht
  let dot : MvPolynomial (ι ⊕ ι) ℤ := ∑ i, X (.inl i) * X (.inr i)
  have bilinear : Ticket (-dot) m := by
    constructor
    · rw [totalDegree_neg]
      exact totalDegree_finsetSum_le fun i _ =>
        (totalDegree_mul ..).trans (by rw [totalDegree_X, totalDegree_X]; omega)
    · rw [norm_neg]
      refine (norm_sum_le_of_le _ (fun i _ => norm_mul_le _ _)).trans ?_
      simpa [n] using (show (n : ℝ) ≤ Real.exp m by
        refine (Nat.cast_le.mpr (show n ≤ m by omega)).trans ?_
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  let g (i : Option ι) : MvPolynomial (ι ⊕ ι) ℤ := rename Sum.inl (t.f i)
  have budget (i : Option ι) : Ticket (g i) (m * t.D) := by
    constructor
    · exact (totalDegree_rename_le ..).trans ((t.deg _).trans (le_mul_of_one_le_left
        (by simp) mpos))
    · refine (norm_rename_le ..).trans ((ht _).norm_le.trans ?_)
      rw [Real.exp_le_exp, Nat.card_eq_fintype_card, Nat.cast_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hm₁ (by positivity))
      rw [add_mul]
      gcongr
      exact t.deg _
  obtain ⟨P, hP, htP, hV⟩ := h
    (Sum.elim (fun _ => m) (fun _ => m * t.D))
    (by rintro (_|_); exact mpos; exact Nat.mul_pos mpos t.pos)
    (Sum.elim (fun i => i.elim (-dot) (fun j => X (.inr j))) (fun j => g (some j)))
    (Sum.elim (fun _ => 1) (fun _ => g none))
    (by
      rintro ((_ | i) | i)
      · exact bilinear
      · change Ticket (X (.inr i) : MvPolynomial (ι ⊕ ι) ℤ) m
        exact ⟨by rw [totalDegree_X]; exact mpos, by simp [Real.one_le_exp_iff]⟩
      · exact budget _)
    (by rintro (_|_); exact Ticket.one _; exact budget _)
  refine ⟨P, hP, ?_, ?_⟩
  · simpa [n, Fintype.prod_sum_type, mul_pow, mul_assoc] using htP
  · intro R _ x y he b hb
    apply hV R (Sum.elim x (b ∘ some))
    · rintro (i | i)
      · simp
      · simpa [g, aeval_rename] using he.1
    · rintro ((_ | i) | i)
      · simpa [dot] using (eq_neg_of_add_eq_zero_left hb).symm
      · simp
      · simpa [g, aeval_rename] using he.2 i

/-! Specializing y with bounded house:
direct evaluation estimate at archimedean places.
-/

section Specialize

variable {K : Type} [Field K]

/-- Substitute y, keep the linear-form variables. -/
def atTarget (P : Bundle) (y : ι → K) : MvPolynomial (Option ι) K :=
  MvPolynomial.map (aeval y).toRingHom (sumAlgEquiv ℤ (Option ι) ι P)

omit [Fintype ι] in
lemma eval_target (P : Bundle) (y : ι → K) {R : Type} [CommRing R]
    (σ : K →+* R) (b : Option ι → R) :
    eval₂Hom σ b (atTarget P y) = aeval (Sum.elim b (σ ∘ y)) P := by
  have e : σ.comp (aeval (R := ℤ) y).toRingHom =
      eval₂Hom (algebraMap ℤ R) (σ ∘ y) := by
    apply RingHom.ext
    intro p
    exact comp_aeval_apply y σ.toIntAlgHom _
  rw [atTarget, eval₂Hom_map_hom, e, eval₂Hom_sumAlgEquiv]
  rfl

omit [Fintype ι] in
lemma open_target (P : Bundle) (h : P ≠ 0) :
    ∃ g : MvPolynomial ι ℚ, g ≠ 0 ∧
      ∀ (K : Type) [Field K] [CharZero K] (y : ι → K), aeval y g ≠ 0 → atTarget P y ≠ 0 := by
  have hn := (map_ne_zero_iff _ (sumAlgEquiv ℤ (Option ι) ι).injective).mpr h
  rw [Ne, MvPolynomial.ext_iff, not_forall] at hn
  obtain ⟨d, hd⟩ := hn
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hd
  refine ⟨_, (map_ne_zero_iff _ (MvPolynomial.map_injective (algebraMap ℤ ℚ)
    (FaithfulSMul.algebraMap_injective ..))).mpr hd, ?_⟩
  intro K _ _ y hy hz
  apply hy
  rw [aeval_map_algebraMap]
  change (aeval y).toRingHom _ = _
  rw [← coeff_map, ← atTarget, hz, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

open scoped MvPolynomialNorm in
lemma cost [MahlerHeightLaws] [NumberField K] (P : Bundle) {d : ℕ} (ht : Ticket P d)
    (y : ι → K) (hi : ∀ i, IsIntegral ℤ (y i))
    (hs : ∀ (σ : K →+* ℂ) i, ‖σ (y i)‖ ≤ 2) (hy : atTarget P y ≠ 0) :
    ma (atTarget P y) ≤ 2 * d := by
  apply MahlerHeightLaws.ma_le (hp := hy)
  · have : (aeval (R := ℤ) y).range ≤ integralClosure ℤ K := by
      rw [aeval_range, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact hi i
    intro e
    rw [atTarget, coeff_map]
    exact this ⟨_, rfl⟩
  · intro σ θ
    have hB : 2 ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
    rw [eval_map, ← coe_eval₂Hom, eval_target, aeval_eq_eval₂Hom]
    refine (norm_eval₂Hom_le_pow (by simp [Int.norm_eq_abs]) (Real.one_le_exp zero_le_one)
      (by
        rintro (i | i)
        · simp [phase]
        · exact (hs σ i).trans hB) P).trans ?_
    rw [← Real.exp_nat_mul, mul_one, two_mul, Real.exp_add]
    gcongr
    · exact ht.2
    · exact ht.1

end Specialize

/-! Extracting linear factors. -/

section Factors

variable {F K : Type} [Field F] [Field K]

def aff (x : ι → F) (j : Option ι) : F := j.elim 1 x

omit [Fintype ι] in
lemma aff_ne (x : ι → F) : aff x ≠ 0 :=
  Function.ne_iff.mpr ⟨none, one_ne_zero⟩

lemma relprime {x y : ι → F} (hxy : x ≠ y) :
    IsRelPrime (linear (aff x)) (linear (aff y)) := by
  apply (irreducible_linear (aff_ne _)).isRelPrime_iff_not_dvd.mpr
  intro hd
  obtain ⟨u, hu⟩ := (irreducible_linear (aff_ne _)).associated_of_dvd
    (irreducible_linear (aff_ne _)) hd
  obtain ⟨c, _, e⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [e] at hu
  have h (j) : aff x j * c = aff y j := by
    rw [← coeff_single_linear (aff x), ← coeff_single_linear (aff y),
      mul_comm, ← coeff_C_mul, mul_comm (C c), hu]
  have h1 : c = 1 := by simpa [aff] using h none
  exact hxy (funext fun i => by simpa [aff, h1] using h (some i))

/-- The linear factor, by working in the quotient by that factor. -/
lemma factor {t : MapConcentration.Tree ι} {P : Bundle} (hp : Relation t P)
    [Algebra K F] (x : ι → F) (y : ι → K)
    (hg : Graph t x (algebraMap K F ∘ y)) :
    linear (aff x) ∣ (atTarget P y).map (algebraMap K F) := by
  let I := Ideal.span {linear (aff x)}
  let q := Ideal.Quotient.mk I
  let σ := q.comp C
  have h : q (linear (aff x)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  have e : q = eval₂Hom σ (q ∘ X) := by ext; all_goals simp [σ]
  rw [e, eval₂Hom_map_hom, eval_target]
  apply hp _ _ _ (hg.map σ)
  rw [linear, Fintype.sum_option] at h
  simpa [aff, σ] using h

end Factors

/-- If x separates embeddings and each conjugate gives
a linear factor, pay relative degree and total height. -/
lemma both [MahlerHeightLaws] {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (x : ι → L) (p : MvPolynomial (Option ι) K)
    (hp : p ≠ 0)
    (F : Type) [Field F] [IsAlgClosed F] [Algebra K F]
    (hsep : Function.Injective (fun σ : L →ₐ[K] F => σ ∘ x))
    (hd : ∀ σ : L →ₐ[K] F, linear (aff (σ ∘ x)) ∣ p.map (algebraMap K F)) :
    Module.finrank K L ≤ p.totalDegree ∧
    Module.finrank K L * Arith.affineHeight x ≤ ma p := by
  have hne := (map_ne_zero_iff _
    (map_injective _ (algebraMap K F).injective)).mpr hp
  have dvd := Fintype.prod_dvd_of_isRelPrime (fun _ _ ne => relprime (hsep.ne ne)) hd
  constructor
  · refine le_trans ?_ ((totalDegree_le_of_dvd_of_isDomain dvd hne).trans
      (totalDegree_map_le ..))
    refine le_trans ?_ (degreeOf_le_totalDegree _ none)
    rw [degreeOf_prod_eq _ _ (by exact fun _ _ => linear_ne_zero (aff_ne _)),
      ← AlgHom.card K L F, ← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun σ _ => ?_
    simpa using (degreeOf_le_iff (n := none) (f := linear (aff (σ ∘ x)))).mp le_rfl
      (Finsupp.single none 1) (mem_support_iff.mpr
        (by rw [coeff_single_linear]; exact one_ne_zero))
  · refine (mul_le_mul_of_nonneg_left (MahlerHeightLaws.ma_linear_lower (aff x))
      (by positivity)).trans ?_
    apply (MahlerHeightLaws.ma_orbit F (aff x) hp).1
    have e (σ : L →ₐ[K] F) : σ ∘ aff x = aff (σ ∘ x) := funext fun j =>
      by cases j <;> simp [aff]
    simpa only [e] using dvd

/-- Cost per preimage times degree. On a dense principal open in
the target. Over number fields K ⊆ L; `x` separates embeddings
over K and maps to y. Cost includes a unit plus affine height.

Apply the eliminant relation. Every conjugate contributes a
linear factor to the specialization P_y. Thus the degree of P_y
pays the unit for each; and its Mahler measure pays the height for
each (the linear factors have measure at least the height). -/
public theorem price [MahlerHeightLaws] (A : ℝ) :
    ∃ c > (0 : ℝ), ∀ (t : MapConcentration.Tree ι), t.Light A →
      ∃ g : MvPolynomial ι ℚ, g ≠ 0 ∧
      ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
        [Algebra K L] (x : ι → L) (y : ι → K),
        (∀ i, IsIntegral ℤ (y i)) →
        (∀ (σ : K →+* ℂ) i, ‖σ (y i)‖ ≤ 2) →
        aeval y g ≠ 0 →
        Graph t x (algebraMap K L ∘ y) →
        (∀ (F : Type) [Field F] [Algebra K F],
          Function.Injective fun σ : L →ₐ[K] F => σ ∘ x) →
        Module.finrank K L * (1 + Arith.affineHeight x) ≤ c * t.D ^ Nat.card ι := by
  obtain ⟨c, hc, h⟩ := elimination (ι := ι) A
  refine ⟨3 * c, by positivity, ?_⟩
  intro t ht
  obtain ⟨P, hP, htP, hp⟩ := h t ht
  obtain ⟨g, hg, hopen⟩ := open_target P hP
  refine ⟨g, hg, ?_⟩
  intro K L _ _ _ _ _ x y hi hs hy hxy hsep
  have hne := hopen K y hy
  have hb := both x (atTarget P y) hne (AlgebraicClosure K) (hsep _)
    fun σ => factor hp _ _ (by simpa [Function.comp_def] using hxy.map σ.toRingHom)
  rw [mul_add, mul_one, Nat.card_eq_fintype_card]
  have hd := (hb.1.trans (totalDegree_map_le ..)).trans
    ((totalDegree_sumAlgEquiv_le ..).trans htP.1)
  refine (add_le_add (Nat.cast_le.mpr hd) (hb.2.trans (cost P htP y hi hs hne))).trans ?_
  push_cast
  exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds

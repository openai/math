module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.AffineChart
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Jacobson.Ring

/-!
# Places on an affine chart

Adic valuations at height-one primes give all places here; in fact
all proper valuation rings containing the chart. We can use some
maximal ideal above the center, and the fact that the associated
valuation ring is maximal among proper ones. Cf. also
`OAI/Computability/BorderVNP/BranchCurveDVR.lean` for related results.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

namespace FunctionField

open IsDedekindDomain WithZero

variable {F : Type} [Field F] [Algebra K F]

section

variable {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]

def atPrime (m : HeightOneSpectrum A) : Place F where
  ord x := -log (m.valuation F x)
  ord_zero := by simp
  ord_mul hx hy := by
    rw [map_mul, log_mul ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy), neg_add]
  min_ord_le {x y} h := by
    have le {a b : ℤᵐ⁰} (hne : a ≠ 0) (hab : a ≤ b) : - log b ≤ - log a :=
      neg_le_neg ((log_le_log hne (ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hab))).mpr hab)
    have hne := (map_ne_zero (m.valuation F)).mpr h
    rcases le_max_iff.mp ((m.valuation F).map_add x y) with h' | h'
    · exact min_le_of_left_le (le hne h')
    · exact min_le_of_right_le (le hne h')
  ord_algebraMap a := by
    by_cases ha : a = 0
    · simp [ha]
    have h : algebraMap K A a ∉ m.asIdeal :=
      m.asIdeal.notMem_of_isUnit ((isUnit_iff_ne_zero.mpr ha).map _)
    rw [IsScalarTower.algebraMap_apply K A F,
      m.valuation_eq_one_iff_notMem.mpr h, log_one, neg_zero]
  exists_ord_one := by
    obtain ⟨π, hπ⟩ := m.valuation_exists_uniformizer F
    exact ⟨π, by rw [hπ, log_exp, neg_neg]⟩

variable (m : HeightOneSpectrum A)

theorem ord_at (x : F) :
    (atPrime m).ord x = -log (m.valuation F x) := by rfl

theorem reg_at {x : F} : (atPrime m).Reg x ↔ m.valuation F x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Place.Reg, ord_at, neg_nonneg, ← log_one,
    log_le_log ((map_ne_zero _).mpr hx) one_ne_zero]

theorem van_at {x : F} : (atPrime m).Van x ↔ m.valuation F x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [(atPrime m).van_iff hx, ord_at, Left.neg_pos_iff, ← log_one,
    log_lt_log ((map_ne_zero _).mpr hx) one_ne_zero]

theorem reg_in (x : A) : (atPrime m).Reg (x : F) :=
  (reg_at m).mpr (m.valuation_le_one _)

theorem van_in (x : A) : (atPrime m).Van (x : F) ↔ x ∈ m.asIdeal :=
  (van_at m).trans (m.valuation_lt_one_iff_mem x)

theorem atPrime_inj {m n : HeightOneSpectrum A} (h : atPrime m = atPrime n) : m = n := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [← van_in, ← van_in, h]

theorem surj_val (nf : ¬ IsField A) (V : ValuationSubring F) (hne : V ≠ ⊤)
    (h : A.toSubring ≤ V.toSubring) :
    ∃ m : HeightOneSpectrum A, ∀ x, (atPrime m).Reg x ↔ x ∈ V := by
  let i : A →+* V := Subring.inclusion h
  let p := (IsLocalRing.maximalIdeal V).comap i
  obtain ⟨q, hq, hle⟩ := p.exists_le_maximal (Ideal.IsPrime.ne_top inferInstance)
  let n : HeightOneSpectrum A :=
    ⟨q, hq.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hq nf⟩
  suffices he : n.valuationSubringAtPrime F = V by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at he
    exact ⟨n, fun x => by rw [reg_at, ← he]; rfl⟩
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hne
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  intro x hx
  obtain ⟨z, d, hd⟩ := n.exists_primeCompl_mul_eq_of_integer x hx
  have hu : IsUnit (i d.val) := by
    by_contra hu
    exact d.property (hle (show d.val ∈ p from hu))
  have h1 : V.valuation (algebraMap A F d.val) = 1 := (V.valuation_eq_one_iff _).mp hu
  rw [← V.valuation_le_one_iff, ← mul_one (V.valuation x), ← h1, ← map_mul, hd, h1]
  exact (V.valuation_le_one_iff _).mpr (h z.property)

theorem Chart.surj {x : F} (ha : Chart x A) {P : Place F} (hx : P.Reg x) :
    ∃ m : HeightOneSpectrum A, atPrime m = P := by
  obtain ⟨m, hm⟩ := surj_val ha.not_field P.valSub P.valSub_ne_top (ha.le_O hx)
  exact ⟨m, Place.ext_of_reg_imp fun z => (hm z).mp⟩

theorem Chart.mem_of_reg {x : F} (ha : Chart x A) {y : F}
    (hy : ∀ P : Place F, P.Reg x → P.Reg y) : y ∈ A := by
  obtain ⟨z, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F y
    (fun n : HeightOneSpectrum A => (reg_at n).mp (hy _ (reg_in n ⟨x, ha.mem⟩)))
  exact z.property

end

-- Nullstellensatz pattern, cf. Transcendence/Curves/Patching.lean.
open scoped RingTheory

theorem constants_surj {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (m : Ideal A) [m.IsMaximal] :
    Function.Surjective (algebraMap K (A ⧸ m)) := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2

private theorem sub_mem {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (m : Ideal A) [m.IsMaximal] (x : A) : ∃ a : K, x - algebraMap K A a ∈ m := by
  obtain ⟨a, ha⟩ := constants_surj m (Ideal.Quotient.mk m x)
  exact ⟨a, by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact ha.symm⟩

theorem placeTheory : PlaceTheory where
  residue {F} _ _ _ P x hx := by
    by_cases hn : Nonconstant x
    · obtain ⟨A, _, _, _, ha⟩ := chart hn
      obtain ⟨m, rfl⟩ := ha.surj hx
      obtain ⟨a, h⟩ := sub_mem m.asIdeal ⟨x, ha.mem⟩
      exact ⟨a, (van_in m _).mpr h⟩
    · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hn
      exact ⟨a, by simp⟩
  place_of_not_top {F} _ _ _ V hne h := by
    obtain ⟨x, hn, hx⟩ : ∃ x : F, Nonconstant x ∧ x ∈ V := by
      obtain ⟨y, hy⟩ := exists_nonconstant F
      rcases V.mem_or_inv_mem y with h | h
      · exact ⟨_, hy, h⟩
      · exact ⟨_, hy.inv, h⟩
    obtain ⟨A, _, _, _, ha⟩ := chart hn
    obtain ⟨m, hm⟩ := surj_val ha.not_field V hne (ha.le_val h hx)
    exact ⟨_, hm⟩

section
variable [IsCurve F]
  {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
  {x : F}

attribute [local instance] placeTheory

theorem res_zero (m : HeightOneSpectrum A) (y : A) :
    (atPrime m).res y = 0 ↔ y ∈ m.asIdeal := by
  rw [(atPrime m).res_eq_zero_iff (reg_in m y), van_in]

theorem Chart.inj (ha : Chart x A) {P Q : Place F} (hp : P.Reg x) (hq : Q.Reg x)
    (h : ∀ y : A, P.res y = Q.res y) : P = Q := by
  obtain ⟨m, rfl⟩ := ha.surj hp
  obtain ⟨n, rfl⟩ := ha.surj hq
  refine congrArg _ (HeightOneSpectrum.ext (Ideal.ext fun y => ?_))
  rw [← res_zero, ← res_zero, h]

omit [IsCurve F] in
theorem Chart.of_hom (ha : Chart x A) (f : A →ₐ[K] K) :
    ∃ P : Place F, P.Reg x ∧ ∀ y : A, P.res y = f y := by
  have hm : (RingHom.ker f).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective f (fun a => ⟨algebraMap K A a, by simp⟩)
  let m : HeightOneSpectrum A :=
    ⟨_, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm ha.not_field⟩
  refine ⟨atPrime m, reg_in m ⟨x, ha.mem⟩, fun y => ?_⟩
  apply (atPrime m).res_eq_of_van_sub
  apply (van_in m (y - algebraMap K A (f y))).mpr
  change f _ = 0
  simp

theorem separate (P Q : Place F) (hne : P ≠ Q) {t : F} (ht : Nonconstant t)
    (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x := by
  by_contra! h
  obtain ⟨B, _, _, _, hb⟩ := chart ht
  have hmem : t ∈ Algebra.adjoin K {t} := Algebra.subset_adjoin (Set.mem_singleton _)
  exact hne (hb.inj hp hq (fun y => h y (hb.integral hmem y.property)))

theorem local_num (P : Place F) {S : Subalgebra K F} {t : F}
    (ht : t ∈ S) (hn : Nonconstant t) (hp : S ≤ P.O) (hx : P.Reg x) :
    ∃ y : F, IsIntegral S y ∧ P.res y ≠ 0 ∧ IsIntegral S (x * y) := by
  obtain ⟨B, _, _, _, hb⟩ := chart hn
  obtain ⟨m, rfl⟩ := hb.surj (hp ht)
  obtain ⟨z, d, e⟩ := m.exists_primeCompl_mul_eq_of_integer x ((reg_at m).mp hx)
  refine ⟨algebraMap B F d.val, hb.integral ht d.val.property,
    fun h => d.property ((res_zero m d.val).mp h), ?_⟩
  rw [e]
  exact hb.integral ht z.property

end

end FunctionField

end OAI.NumberTheory.Vojta.Unbounded.Four

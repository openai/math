module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.FamilyBounds
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
public import Mathlib.Analysis.Analytic.Polynomial
import OAI.Analysis.SchwarzZeros
import OAI.NumberTheory.Transcendence.Shared.Cover
import OAI.NumberTheory.Transcendence.Shared.PowerGrade

/-!
# Algebraic interpolation on reciprocal grids

A uniform degree and height bound on the values of an analytic map on
growing reciprocal grids gives a controlled polynomial identity for the map.
The auxiliary polynomial comes from packing polynomial values at the initial
grid, and its vanishing propagates by a Schwarz estimate and a Liouville bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.GridInterpolation

open Real Metric MvPolynomial Filter

variable {ι : Type} [Fintype ι]

section Liouville

open Emb

variable {K : Type} [Field K] [CharZero K]
  {P : MvPolynomial ι ℤ} {d h c : ℝ}

omit [CharZero K] in
lemma embedding_aeval_le (w : Emb K) (hp : IntMvSize d h P)
    (hc : 0 ≤ c) {x : ι → K} (hx : ∀ i, w.abv (x i) ≤ exp c) :
    w.abv (aeval x P) ≤ exp (w.arch (Nat.card ι * d + h) + d * c) := by
  change w.abv (eval₂ _ x P) ≤ _
  rw [arch_add, add_assoc, eval₂_eq]
  refine w.abv_sum_le_of_card (card_support_exp hp.deg) ?_
  intro m hm
  apply w.abv_mul_le
  · apply w.abv_intCast_le
    exact hp.coeff m
  · refine (w.abv_prod_le (fun i _ => w.abv_pow_le (hx i) (m i))).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, exp_le_exp]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (le_totalDegree hm)).trans hp.deg) hc

lemma norm_aeval_le (hp : IntMvSize d h P) (hc : 0 ≤ c)
    {x : ι → ℂ} (hx : ‖x‖ ≤ exp c) :
    ‖aeval x P‖ ≤ exp (Fintype.card ι * d + h + d * c) := by
  rw [← Nat.card_eq_fintype_card]
  exact embedding_aeval_le (K := ℂ) ⟨none, RingHom.id ℂ⟩ hp hc
    (fun i => (norm_le_pi_norm x i).trans hx)

lemma height_aeval_le [Algebra.IsAlgebraic ℚ K] (hp : IntMvSize d h P) (hh : 0 ≤ h)
    (x : ι → K) :
    height (aeval x P) ≤ Nat.card ι * d + h + d * affineHeight x := by
  have fin := Set.finite_range x
  have hd := (Nat.cast_nonneg _).trans hp.deg
  exact ((budget_arch (by positivity)).add ((budget_logsAff fin).mul hd)).aff
    fun w _ => embedding_aeval_le w hp (w.logsAff_nonneg fin) (w.abv_le_exp_logsAff fin)

lemma exp_le_norm_aeval (hp : IntMvSize d h P) (hh : 0 ≤ h)
    {x : ι → ℂ} (hx : HasBoundedHeightCost x c) (hne : aeval x P ≠ 0) :
    exp (-(c * (Fintype.card ι * d + h + d * c))) ≤ ‖aeval x P‖ := by
  rw [← Nat.card_eq_fintype_card]
  let := jointDegree_pos_iff.mp hx.pos
  let z := aeval (jointRep x) P
  have ez : aeval x P = (jointField x).val z := by
    rw [show (jointField x).val z =
      (((jointField x).val.restrictScalars ℤ).comp (aeval (jointRep x))) P from rfl, comp_aeval]
    rfl
  rw [ez] at hne ⊢
  refine le_trans ?_ (le_norm_map (jointField x).val.toRingHom (show z ≠ 0 from
    fun e => hne (e ▸ map_zero _)))
  rw [exp_le_exp, neg_le_neg_iff]
  have hx' := hx.le
  unfold heightCost at hx'
  have hd := (Nat.cast_nonneg _).trans hp.deg
  have hj : (jointDegree x : ℝ) ≤ c := by linarith [affineHeight_nonneg x]
  refine mul_le_mul ?_ ?_ (height_nonneg _) ((Nat.cast_nonneg _).trans hj)
  · refine le_trans ?_ hj
    rw [Nat.cast_le, jointDegree_eq]
    exact minpoly.natDegree_le z
  · have ha : affineHeight x = affineHeight (jointRep x) :=
      affineHeight_map (jointField x).val (jointRep x)
    refine (height_aeval_le hp hh (jointRep x)).trans ?_
    rw [← ha]
    gcongr
    linarith

end Liouville

namespace BoundedPolynomials

abbrev CoefficientTable (ι : Type) (D : ℕ) := (ι → Fin D) → Fin ⌈exp D⌉₊

variable {D : ℕ}

lemma exp_le_card : exp ((D : ℝ) ^ (Fintype.card ι + 1)) ≤ Nat.card (CoefficientTable ι D) := by
  rw [CoefficientTable, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
    Nat.card_eq_fintype_card, Nat.cast_pow, pow_succ, ← Nat.cast_pow, exp_nat_mul]
  gcongr
  exact Nat.le_ceil _

def monomialIndex : (ι → Fin D) ↪ (ι →₀ ℕ) where
  toFun a := Finsupp.equivFunOnFinite.symm (fun i => a i)
  inj' := by
    intro a b h
    funext i
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)

def polynomial (a : CoefficientTable ι D) : MvPolynomial ι ℤ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.embDomain monomialIndex
    (Finsupp.equivFunOnFinite.symm fun i => (a i).val))

lemma coeff_polynomial_monomialIndex (a : CoefficientTable ι D) (i) :
    (polynomial a).coeff (monomialIndex i) = (a i).val := by
  change Finsupp.embDomain monomialIndex _ (monomialIndex i) = _
  simp

lemma coeff_polynomial_eq_zero (a : CoefficientTable ι D) (m) (h : m ∉ Set.range (@monomialIndex ι _ D)) :
    (polynomial a).coeff m = 0 :=
  Finsupp.embDomain_of_notMem_range monomialIndex _ m h

lemma polynomial_injective : Function.Injective (polynomial : CoefficientTable ι D → _) := by
  intro a b h
  funext i
  apply Fin.ext
  rw [← Nat.cast_inj (R := ℤ), ← coeff_polynomial_monomialIndex, ← coeff_polynomial_monomialIndex, h]

lemma totalDegree_polynomial_le (a : CoefficientTable ι D) :
    (polynomial a).totalDegree ≤ Fintype.card ι * D := by
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨i,rfl⟩ : m ∈ Set.range (@monomialIndex ι _ D) :=
    not_not.mp fun h => mem_support_iff.mp hm (coeff_polynomial_eq_zero a m h)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact (Finset.sum_le_sum (g := fun _ => D)
    (fun j _ => (i j).isLt.le)).trans (by simp)

lemma coeff_nonneg_le (a : CoefficientTable ι D) (m) : (↑((polynomial a).coeff m) : ℝ) ∈ Set.Icc 0 (exp D) := by
  by_cases hm : m ∈ Set.range (@monomialIndex ι _ D)
  · obtain ⟨i, rfl⟩ := hm
    rw [coeff_polynomial_monomialIndex, Int.cast_natCast]
    exact ⟨by positivity, (Nat.lt_ceil.mp (a i).isLt).le⟩
  · rw [coeff_polynomial_eq_zero _ _ hm, Int.cast_zero]
    exact ⟨le_rfl, by positivity⟩

lemma size_polynomial (a : CoefficientTable ι D) : IntMvSize (Fintype.card ι * D) D (polynomial a) := by
  refine ⟨by exact_mod_cast totalDegree_polynomial_le a, fun m => ?_⟩
  rw [Int.norm_eq_abs, abs_of_nonneg (coeff_nonneg_le a m).1]
  exact (coeff_nonneg_le a m).2

lemma size_sub (a b : CoefficientTable ι D) : IntMvSize (Fintype.card ι * D) D (polynomial a - polynomial b) := by
  constructor
  · exact_mod_cast (totalDegree_sub ..).trans (max_le (totalDegree_polynomial_le a) (totalDegree_polynomial_le b))
  intro m
  obtain ⟨h,h'⟩ := coeff_nonneg_le a m
  obtain ⟨g,g'⟩ := coeff_nonneg_le b m
  have eq : (polynomial a - polynomial b).coeff m =
      (polynomial a).coeff m - (polynomial b).coeff m := coeff_sub ι _ _ _
  rw [Int.norm_eq_abs, show coeff m (polynomial a - polynomial b) = _ from eq,
    Int.cast_sub, abs_le]
  constructor <;> linarith

end BoundedPolynomials

def reciprocalPoint (n : ℕ) : ℂ := ((n + 8 : ℕ) : ℂ)⁻¹

lemma reciprocalPoint_injective : Function.Injective reciprocalPoint := by
  intro i j e
  simpa [reciprocalPoint] using e

lemma norm_reciprocalPoint_le (n : ℕ) : ‖reciprocalPoint n‖ ≤ 1/8 := by
  rw [reciprocalPoint, norm_inv, Complex.norm_natCast, one_div]
  gcongr
  simp

/-- Scalar grid points < n (off zero). -/
def reciprocalGrid (n : ℕ) : Set ℂ := Set.range (fun i : Fin n => reciprocalPoint i)

lemma reciprocalGrid_mono : Monotone reciprocalGrid := by
  rintro m n e z ⟨i, rfl⟩
  exact ⟨i.castLE e, rfl⟩

lemma norm_le_of_mem_reciprocalGrid {n} {z} (hz : z ∈ reciprocalGrid n) : ‖z‖ ≤ 1/8 := by
  obtain ⟨i, rfl⟩ := hz
  exact norm_reciprocalPoint_le _

section Propagate

open Function

variable {f : (ι → ℂ) → ℂ} {M : ℝ}

def VanishesOnGrid (f : (ι → ℂ) → ℂ) (S : Set ℂ) := ∀ x, (∀ i, x i ∈ S) → f x = 0

lemma vanishesOnGrid_of_decay {S T : Set ℂ} (hs : S ⊆ T) (ht : ∀ z ∈ T, ‖z‖ ≤ 1/8) (hm : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hb : ∀ x ∈ closedBall 0 1, ‖f x‖ ≤ M)
    (gap : ∀ x, (∀ i, x i ∈ T) → f x ≠ 0 →
      ∃ n, reciprocalGrid n ⊆ S ∧ M * (1/2)^n < ‖f x‖)
    (hz : VanishesOnGrid f S) : VanishesOnGrid f T := by
  classical
  suffices ∀ s : Finset ι, ∀ x, (∀ i, x i ∈ T) → (∀ i ∉ s, x i ∈ S) → f x = 0 from
    fun x hx => this Finset.univ x hx (by simp)
  intro s
  induction s using Finset.induction with
  | empty => exact fun x _ he => hz x (by simpa using he)
  | insert i s _ ih =>
    intro x hx he
    by_contra hn
    obtain ⟨n, hS, h⟩ := gap x hx hn
    have u : Differentiable ℂ (update x i) := by
      refine differentiable_pi.mpr fun j => ?_
      obtain rfl | hji := eq_or_ne j i
      · simp
      · simp [hji]
    have um : Set.MapsTo (update x i) (closedBall 0 1) (closedBall 0 1) := by
      intro z hz'
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      obtain rfl | hji := eq_or_ne j i
      · simpa using hz'
      · simpa [hji] using (ht _ (hx j)).trans (show _ ≤ 1 by norm_num)
    apply h.not_ge
    rw [← update_eq_self i x]
    refine OAI.Analysis.norm_le_half_pow_of_zeros zero_lt_one hm reciprocalPoint_injective norm_reciprocalPoint_le n (hf.comp u.differentiableOn um)
      (fun z hz' => hb _ (um (sphere_subset_closedBall hz'))) ?_ (ht _ (hx i))
    intro k hk
    have hk' := hS (show reciprocalPoint k ∈ reciprocalGrid n from ⟨⟨k,hk⟩, rfl⟩)
    refine ih _ ?_ ?_
    · intro j
      obtain rfl | hji := eq_or_ne j i
      · simpa using hs hk'
      · simpa [hji] using hx j
    · intro j hj
      obtain rfl | hji := eq_or_ne j i
      · simpa using hk'
      · simpa [hji] using he j (by simp [hji, hj])

lemma vanishesOn_closedBall_of_vanishesOnGrid (hm : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hb : ∀ x ∈ closedBall 0 1, ‖f x‖ ≤ M)
    (hz : ∀ n, VanishesOnGrid f (reciprocalGrid n)) :
    VanishesOnGrid f {z | ‖z‖ ≤ 1/8} := by
  refine vanishesOnGrid_of_decay (S := Set.range reciprocalPoint) (by rintro _ ⟨n,rfl⟩; exact norm_reciprocalPoint_le n)
    (fun _ h => h) hm hf hb ?_ ?_
  · intro x _ hn
    have : Tendsto (fun n : ℕ => M * (1/2)^n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul M
    obtain ⟨n, h⟩ := (this.eventually (gt_mem_nhds (norm_pos_iff.mpr hn))).exists
    exact ⟨n, by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩, h⟩
  intro x hx
  choose g hg using hx
  obtain ⟨n, hn⟩ := (Set.finite_range g).bddAbove
  exact hz (n + 1) x fun i => ⟨⟨g i, Nat.lt_succ_of_le (hn (Set.mem_range_self i))⟩, hg i⟩

end Propagate

lemma exists_norm_sub_lt_of_card {α E : Type} [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {U L : ℝ} (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hm : exp (Module.finrank ℝ E * (U + L + 2)) < Nat.card α)
    {f : α → E} (hb : ∀ i, ‖f i‖ ≤ exp U) :
    ∃ i j, i ≠ j ∧ ‖f i - f j‖ < exp (-L) := by
  by_contra! h
  have hc := Packing.card_le (exp_pos (-L)) (exp_pos U).le Finset.univ f 0
    (fun i _ => by simpa using hb i) (fun i _ j _ hij => by
      simpa only [dist_eq_norm] using h i j hij)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hc
  apply hm.not_ge (hc.trans ?_)
  rw [exp_nat_mul]
  gcongr
  rw [exp_add, mul_div_assoc, ← exp_sub, sub_neg_eq_add]
  nlinarith [one_le_exp (add_nonneg hU hL), add_one_le_exp 2]

local notation "d" => Fintype.card ι
local notation "e" => Fintype.card (Option ι)

section Numbers

variable (ι)

def degreeExponent := 10 * (d + 2)
def gridExponent := degreeExponent ι + 5
def gridSize (t : ℕ) := t ^ gridExponent ι
def polynomialSize (t : ℕ) := t ^ degreeExponent ι

/-- Logarithmic upper bound for polynomial values. -/
def logUpperBound (t : ℕ) : ℝ := e * (e * polynomialSize ι t) + polynomialSize ι t + (e * polynomialSize ι t) * t

/-- Analogous Liouville bound. -/
def logLowerBoundExponent (t : ℕ) : ℝ := t * logUpperBound ι t

structure GridSizesValid (t : ℕ) : Prop where
  room : (gridSize ι t : ℝ)^d * 2 * (logUpperBound ι t + logLowerBoundExponent ι t + 2) < (polynomialSize ι t : ℝ)^(e+1)
  save : logUpperBound ι t + logLowerBoundExponent ι t < gridSize ι t * log 2
  dimension_le : (e : ℝ) ≤ t

lemma sizesValid : ∀ᶠ t in atTop, GridSizesValid ι t := by
  have hd : PowerGrade (degreeExponent ι) (fun t => (polynomialSize ι t : ℝ)) := by
    simpa [polynomialSize] using PowerGrade.power (degreeExponent ι)
  have hn : PowerGrade (gridExponent ι) (fun t => (gridSize ι t : ℝ)) := by
    simpa [gridSize] using PowerGrade.power (gridExponent ι)
  have he := PowerGrade.const (show (0 : ℝ) < e by positivity)
  have hu : PowerGrade ((degreeExponent ι : ℤ) + 1) (logUpperBound ι) := by
    have := ((he.mul (he.mul hd)).add hd).add ((he.mul hd).mul PowerGrade.base)
    unfold logUpperBound
    simpa using this
  have hl : PowerGrade (1 + ((degreeExponent ι : ℤ) + 1)) (logLowerBoundExponent ι) :=
    PowerGrade.base.mul hu
  have ht := PowerGrade.const (show (0 : ℝ) < 2 by norm_num)
  filter_upwards [(((hn.pow d).mul ht).mul ((hu.add hl).add ht)).lt (hd.pow (e+1)) (by
      simp only [Fintype.card_option, gridExponent, degreeExponent]
      push_cast
      ring_nf
      omega),
    (hu.add hl).lt (hn.mul_const (log_pos one_lt_two)) (by unfold gridExponent; omega),
    eventually_ge_atTop e] with t h g ge
  exact ⟨h,g,Nat.cast_le.mpr ge⟩

lemma reciprocalGrid_step (t : ℕ) : reciprocalGrid (gridSize ι t) ⊆ reciprocalGrid (gridSize ι (t+1)) :=
  reciprocalGrid_mono (Nat.pow_le_pow_left (Nat.le_succ _) _)

end Numbers

variable {F : (ι → ℂ) → Option ι → ℂ} {P : MvPolynomial (Option ι) ℤ} {t s : ℕ}

structure GridBounds (t : ℕ) (F : (ι → ℂ) → Option ι → ℂ) : Prop where
  sizesValid : GridSizesValid ι t
  analytic : AnalyticOnNhd ℂ F (closedBall 0 1)
  bound : ∀ x ∈ closedBall 0 1, ‖F x‖ ≤ exp t
  low : ∀ x, (∀ i, x i ∈ reciprocalGrid (gridSize ι (t+1))) → HasBoundedHeightCost (F x) t

def IsGridSized (t : ℕ) (P : MvPolynomial (Option ι) ℤ) : Prop :=
  IntMvSize (e * polynomialSize ι t) (polynomialSize ι t) P

lemma IsGridSized.mono (hp : IsGridSized t P) (h : t ≤ s) : IsGridSized s P := by
  have : (polynomialSize ι t : ℝ) ≤ polynomialSize ι s := Nat.cast_le.mpr (Nat.pow_le_pow_left h _)
  exact IntMvSize.mono hp (by gcongr) this

namespace GridBounds

variable (h : GridBounds t F)
include h

lemma differentiableOn_aeval (P : MvPolynomial (Option ι) ℤ) :
    DifferentiableOn ℂ (fun x => aeval (F x) P) (closedBall 0 1) :=
  (AnalyticOnNhd.aeval_mvPolynomial
    (fun i x hx => ((ContinuousLinearMap.proj i).analyticAt _).comp (h.analytic x hx))
    P).differentiableOn

lemma norm_aeval_le (hp : IsGridSized t P) (x) (hx : x ∈ closedBall 0 1) :
    ‖aeval (F x) P‖ ≤ exp (logUpperBound ι t) :=
  GridInterpolation.norm_aeval_le hp (by positivity) (h.bound x hx)

lemma exp_le_norm_aeval (hp : IsGridSized t P) (x) (hx : ∀ i, x i ∈ reciprocalGrid (gridSize ι (t+1)))
    (hn : aeval (F x) P ≠ 0) :
    exp (-logLowerBoundExponent ι t) ≤ ‖aeval (F x) P‖ :=
  GridInterpolation.exp_le_norm_aeval hp (by positivity) (h.low x hx) hn

/-- Propagation to the bigger box. -/
lemma vanishesOnGrid_succ (hp : IsGridSized t P) :
    VanishesOnGrid (fun x => aeval (F x) P) (reciprocalGrid (gridSize ι t)) →
    VanishesOnGrid (fun x => aeval (F x) P) (reciprocalGrid (gridSize ι (t+1))) := by
  refine vanishesOnGrid_of_decay (reciprocalGrid_step ι t) (fun _ => norm_le_of_mem_reciprocalGrid) (exp_pos _).le (h.differentiableOn_aeval P) (h.norm_aeval_le hp)
    (fun x hx hn => ⟨_, subset_rfl, lt_of_lt_of_le ?_ (h.exp_le_norm_aeval hp x hx hn)⟩)
  rw [one_div, ← exp_log zero_lt_two, ← exp_neg, ← exp_nat_mul,
    ← exp_add, exp_lt_exp]
  linarith [h.sizesValid.save]

open BoundedPolynomials

/-- Packing on the current box. -/
lemma exists_polynomial_vanishesOnGrid :
    ∃ P, P ≠ 0 ∧ IsGridSized t P ∧ VanishesOnGrid (fun x => aeval (F x) P) (reciprocalGrid (gridSize ι t)) := by
  classical
  let f (j : CoefficientTable (Option ι) (polynomialSize ι t)) (v : ι → Fin (gridSize ι t)) :=
    aeval (F (fun i => reciprocalPoint (v i))) (polynomial j)
  have hm :
      exp (Module.finrank ℝ ((ι → Fin (gridSize ι t)) → ℂ) * (logUpperBound ι t + logLowerBoundExponent ι t + 2)) <
        Nat.card (CoefficientTable (Option ι) (polynomialSize ι t)) := by
    apply lt_of_lt_of_le _ BoundedPolynomials.exp_le_card
    rw [exp_lt_exp, Module.finrank_pi_fintype]
    simpa using h.sizesValid.room
  have hb (j) : ‖f j‖ ≤ exp (logUpperBound ι t) := by
    refine (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun v => h.norm_aeval_le (size_polynomial j) _ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (norm_reciprocalPoint_le _).trans (by norm_num)
  obtain ⟨j,k,ne,hjk⟩ := exists_norm_sub_lt_of_card (by unfold logUpperBound; positivity) (by unfold logLowerBoundExponent logUpperBound; positivity)
    hm hb
  refine ⟨polynomial j - polynomial k, sub_ne_zero.mpr (BoundedPolynomials.polynomial_injective.ne ne), BoundedPolynomials.size_sub j k,
    fun x hx => ?_⟩
  by_contra hn
  apply (h.exp_le_norm_aeval (BoundedPolynomials.size_sub j k) x (fun i => reciprocalGrid_step ι t (hx i)) hn).not_gt
  choose v hv using hx
  rw [← show (fun i => reciprocalPoint (v i)) = x from funext hv, map_sub]
  exact (norm_le_pi_norm (f j - f k) v).trans_lt hjk

end GridBounds

/-- Algebraicity by interpolation on a growing grid, uniformly. -/
theorem exists_polynomial_eventually_aeval_eq_zero (ι : Type) [Fintype ι] :
    ∀ᶠ t : ℕ in atTop, ∀ F : (ι → ℂ) → Option ι → ℂ,
      AnalyticOnNhd ℂ F (closedBall 0 1) →
      (∀ x ∈ closedBall 0 1, ‖F x‖ ≤ exp t) →
      (∀ s : ℕ, t ≤ s → ∀ x, (∀ i, x i ∈ reciprocalGrid (gridSize ι (s+1))) → HasBoundedHeightCost (F x) s) →
      ∃ P, P ≠ 0 ∧ IntMvSize ((t : ℝ)^(degreeExponent ι + 1)) ((t : ℝ)^(degreeExponent ι + 1)) P ∧
        ∀ᶠ x in nhds 0, aeval (F x) P = 0 := by
  filter_upwards [eventually_forall_ge_atTop.mpr (sizesValid ι),
    eventually_ge_atTop 1] with t r ht F ha hb hl
  have hs (s) (le : t ≤ s) : GridBounds s F :=
    ⟨r s le, ha, fun x hx => (hb x hx).trans (by gcongr), hl s le⟩
  have g := hs t le_rfl
  obtain ⟨P,hne,hp,hz⟩ := g.exists_polynomial_vanishesOnGrid
  have main (s) (le : t ≤ s) :
      VanishesOnGrid (fun x => aeval (F x) P) (reciprocalGrid (gridSize ι s)) := by
    induction s, le using Nat.le_induction with
    | base => exact hz
    | succ s le ih => exact (hs s le).vanishesOnGrid_succ (hp.mono le) ih
  refine ⟨P,hne,IntMvSize.mono hp ?_ ?_, ?_⟩
  · rw [polynomialSize, Nat.cast_pow, pow_succ']
    exact mul_le_mul_of_nonneg_right g.sizesValid.dimension_le (by positivity)
  · rw [polynomialSize, Nat.cast_pow, pow_succ']
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast ht)
  have vanishesOnGrid_succ (n) : VanishesOnGrid (fun x => aeval (F x) P) (reciprocalGrid n) := by
    have le : n ≤ gridSize ι (max t n) :=
      (le_max_right ..).trans (Nat.le_self_pow (by unfold gridExponent; omega) _)
    exact fun x hx => main _ (le_max_left t n) x (fun i => reciprocalGrid_mono le (hx i))
  filter_upwards [closedBall_mem_nhds (0 : ι → ℂ) (show 0 < 1/8 by norm_num)] with x hx
  exact vanishesOn_closedBall_of_vanishesOnGrid (exp_pos _).le (g.differentiableOn_aeval P) (g.norm_aeval_le hp) vanishesOnGrid_succ x
    (fun i => (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp hx))

end OAI.NumberTheory.Transcendence.Arith.GridInterpolation

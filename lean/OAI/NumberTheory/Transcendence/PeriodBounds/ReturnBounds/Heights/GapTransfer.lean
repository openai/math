module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Bounds
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Gap
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Height
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.EquationCosts
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.Analysis.GenericTuples
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Transfer of fine gaps

Working entirely on field points, at a single scale at a time.
Gets also estimates to be used on the Tate algebra.

* `wiggle`: perturbation in the packet radius preserves separation
  estimates (and we have upper estimates too) at appropriate costs.
* `Shelf`: using the gaps to infer more flexible ones. Lower bound any
  nonzero value of a polynomial of low complexity with algebraic number
  coefficients, at a tuple of cheaply specified roots. Moreover in
  the base tuple, evaluation even preserves nonvanishing.
  The latter is deduced from the lower bound on nonzero values applied
  locally: if vanishing, our polynomial vanishes on a neighborhood.
* Do the asymptotics: get even a power scale of applicability in
  complexity, dropping the exponent to absorb any polynomial loss;
  still get a power saving in minus-log size.

This builds on the proof of the return bounds. Based on and modifying parts
of OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap (esp. Transfer and Open),
OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation, Arith (esp. AlgHeight.Mv).
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace Heights

open Filter hiding map
open Real MvPolynomial Arith Dioph Elim
open OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap (Fits cost)
open scoped _root_.Topology

variable {F σ ι : Type} [Fintype σ] {K D M d B q : ℝ}

/-! ## Practical information -/

/-- Also used for perturbing the evaluated discriminant in Tate. -/
public lemma wiggle [NormedCommRing F] [NormOneClass F] {a A : σ → F}
    (hD : 10 ≤ D) (hc : (Nat.card σ : ℝ) ≤ D)
    (hK : 0 ≤ K) (ha : ∀ i, ‖a i‖ ≤ D)
    (hA : ∀ i, dist (A i) (a i) ≤ exp (-K))
    {P : MvPolynomial σ ℤ} (hf : Fits D P) :
    dist (aeval A P) (aeval a P) ≤ exp (D^4 - K) ∧ ‖aeval A P‖ ≤ exp (D^4) := by
  have ha' i : ‖a i‖ ≤ D+1 := (ha i).trans (le_add_of_nonneg_right zero_le_one)
  have hu i : ‖A i‖ ≤ D+1 := by
    calc
      ‖A i‖ ≤ ‖a i‖ + dist (A i) (a i) := by
        rw [add_comm]
        simpa using dist_triangle (A i) (a i) 0
      _ ≤ _ := add_le_add (ha i)
        ((hA i).trans (exp_le_one_iff.mpr (neg_nonpos.mpr hK)))
  have hφ (n : ℤ) : ‖algebraMap ℤ F n‖ ≤ ‖n‖ := by simpa using norm_zsmul_le n (1 : F)
  have hone : 1 ≤ D+1 := le_add_of_nonneg_left (by positivity)
  have norm := CoeffBound.norm_le (show CoeffBound D P from hf.2)
  rw [dist_eq_norm]
  simp only [dist_eq_norm] at hA
  exact ⟨(norm_eval₂Hom_sub_le_pow hφ hone (exp_pos _).le hu ha' hA le_rfl).trans
      (by scl only [norm,hD,hc,hf.1]),
    (norm_eval₂Hom_le_pow hφ hone hu P).trans (by scl only [norm,hD,hc,hf.1])⟩

-- Also for later sampling.
public lemma poly_cost [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : MvPolynomial σ F} (hq : 2 ≤ q) (hd : (P.totalDegree : ℝ) ≤ q)
    (hh : ∀ i, height (P.coeff i) ≤ q) :
    affineHeight P.coeff ≤ q^(2 * Nat.card σ + 1) := by
  obtain ⟨e, he⟩ := ((finiteRange_mvCoeff P).image
    (fun z => (minpoly ℚ z).natDegree)).bddAbove
  exact (mvSize_individual le_rfl le_rfl (e := e)
    (fun i => ⟨he ⟨_, Set.mem_range_self i, rfl⟩, hh i⟩)).height.trans (by scl only [hd,hq])


section
variable [Field F] [CharZero F]

public lemma lift_poly (hq : 2 ≤ q) (hqd : q^(2 * Nat.card σ + 1) ≤ d)
    {P : MvPolynomial σ F} (hp : LowPoly q P) :
    ∃ Q : MvPolynomial σ (algebraicClosure ℚ F), map (algebraMap _ F) Q = P ∧ MvSize d d d Q := by
  obtain ⟨deg, E, _, hd, mem, ht⟩ := hp
  have le : E ≤ algebraicClosure ℚ F := le_algebraicClosure ..
  obtain ⟨Q, hQ⟩ : P ∈ Set.range (map (algebraMap (algebraicClosure ℚ F) F)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro z hz
    obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.mp hz
    exact ⟨⟨_, le (mem i)⟩, rfl⟩
  subst P
  rw [Arith.totalDegree_map_of_injective
    (algebraMap (algebraicClosure ℚ F) F).injective] at deg
  simp_rw [coeff_map] at mem ht
  simp_rw [height_map] at ht
  have h : q ≤ d := by scl only [hq,hqd]
  refine ⟨Q,rfl,deg.trans h,?_,(poly_cost hq deg ht).trans hqd⟩
  have le' := IntermediateField.finrank_le_of_le_right (jointField_le.mpr mem)
  rw [← jointDegree_map (algebraMap (algebraicClosure ℚ F) F)]
  exact (Nat.cast_le.mpr le').trans (hd.trans h)

end

/-! ## Quantitative transfer -/

variable [NontriviallyNormedField F]

/-- Like Sidereal.Gate. D is the maximum complexity we know integer
gaps & upper bounds (M) up to, on the disk. Transfer to gaps for
nonzero values at n roots; final complexity d, bound B. -/
public structure Shelf (a : σ → F) (K D M d B : ℝ) (n : ℕ) : Prop where
  gap : ∀ {A}, A ∈ omega a K → ∀ {P}, P ≠ 0 → Fits D P → exp (-M) ≤ ‖aeval A P‖
  cap : ∀ {A}, A ∈ omega a K → ∀ {P}, Fits D P → ‖aeval A P‖ ≤ exp M
  m1 : 1 ≤ M
  size : (Nat.card σ : ℝ) + n + 2 ≤ d
  degree : d ^ cost n ≤ D
  loss : 3 ^ (n+2) * M ≤ B

namespace Shelf

variable {n : ℕ} {a A : σ → F}

public lemma gate {a A : σ → ℂ} (h : Shelf a K D M d B n) (ha : A ∈ omega a K) :
    OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Gate A D M d B n :=
  ⟨fun {_} => h.gap ha, fun {_} => h.cap ha, h.m1, h.size, h.degree, by scl only [h.loss,h.m1]⟩

variable (h : Shelf a K D M d B n)
include h

public lemma one : 1 ≤ d :=
  (one_le_two.trans (le_add_of_nonneg_left (by positivity))).trans h.size

public lemma deg : d ≤ D :=
  (le_self_pow₀ h.one (OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.cost_pos n)).trans h.degree

variable [CharZero F]

-- As Sidereal.Transfer start: prepay for n later root choices.
lemma start (ha : A ∈ omega a K) :
    Bi A (d ^ 12 ^ n) (d ^ 12 ^ n) (d ^ 12 ^ n * d) (3 * M) := by
  have hp : d ≤ d ^ 12 ^ n := le_self_pow₀ h.one (by positivity)
  have hs := (add_le_add_left (le_add_of_nonneg_right (Nat.cast_nonneg n)) 2).trans h.size
  have hh := one_le_mul_of_one_le_of_one_le (h.one.trans hp) h.one
  refine Bi.of_int (hs.trans hp) hh h.m1 ?_
  have c : (d ^ 12 ^ n) ^ 6 * (d ^ 12 ^ n * d) ≤ D := by
    simpa only [cost, pow_succ, pow_mul, ← mul_assoc] using h.degree
  intro P size nz
  have fit := size.mono ((le_mul_of_one_le_right (by positivity) hh).trans c) c
  have pne : P ≠ 0 := fun e => nz (by rw [e, map_zero])
  exact (log_bounds nz).mpr ⟨h.gap ha pne fit, h.cap ha fit⟩

lemma base (ha : A ∈ omega a K) : Bi A d d d (3 * M) := by
  have hp : d ≤ d ^ 12 ^ n := le_self_pow₀ h.one (by positivity)
  exact (h.start ha).mono hp hp (by scl only [h.one,hp]) le_rfl

lemma base_ne (ha : A ∈ omega a K) {P : MvPolynomial σ (algebraicClosure ℚ F)}
    (hp : MvSize d d d P) (hne : P ≠ 0) : aeval A P ≠ 0 := by
  have analytic : AnalyticAt F (fun y : σ → F => aeval y P) A :=
    AnalyticAt.aeval_mvPolynomial (f := fun y : σ → F => y)
      (fun i => (ContinuousLinearMap.proj i : (σ → F) →L[F] F).analyticAt A) P
  intro hz
  apply hne
  apply OAI.Analysis.poly_zero_of_eventually_aeval_zero (x := A)
  filter_upwards [Metric.isOpen_ball.mem_nhds ha,
    analytic.continuousAt.norm.tendsto.eventually (gt_mem_nhds
      (show ‖aeval A P‖ < exp (-(3*M)) by rw [hz, norm_zero]; exact exp_pos _))]
    with y hy lt
  by_contra ne
  exact not_le.mpr lt ((log_bounds ne).mp (h.base hy hp ne)).1

lemma rootGap (hq : 2 ≤ q) (hqd : q^(2 * Nat.card (Option σ) + 1) ≤ d) :
    RootGap a K q (exp (-B)) := by
  intro P hp ne A ha z nz root
  obtain ⟨Q,rfl,hQ⟩ := lift_poly hq hqd hp
  rw [eval_map] at root
  have holds : Holds A Q z := by
    refine ⟨?_, by rw [Polynomial.IsRoot.def, eval_atTuple]; exact root⟩
    have hn : optionEquivLeft _ _ Q ≠ 0 :=
      (map_ne_zero_iff _ (optionEquivLeft _ _).injective).mpr
        (fun e => ne (by rw [e,map_zero]))
    have lc := h.base_ne ha (hQ.optionCoeff _)
      (Polynomial.leadingCoeff_ne_zero.mpr hn)
    rw [← coeff_atTuple] at lc
    exact fun e => lc (by rw [e, Polynomial.coeff_zero])
  exact ((log_bounds nz).mp ((holds_cost holds nz (M := 3 * M) (by scl only [h.m1])
    (fun j => h.base ha (hQ.optionCoeff j))).trans (by scl only [h.m1,h.loss]))).1

omit h

omit [Fintype σ] in
public lemma widen (hd : 1 ≤ d) {P : MvPolynomial (Option σ) ℤ} (hf : Fits d P)
    {z : F} (hz : Holds A P z) :
    ∃ Q : MvPolynomial (Option σ) (algebraicClosure ℚ F), MvSize d d d Q ∧ Holds A Q z := by
  refine ⟨_, (IntMvSize.mvSize _ hf (zero_le_one.trans hd)).mono le_rfl hd le_rfl, ?_⟩
  change Holds A (map (algebraMap ℤ (algebraicClosure ℚ F)) P) z
  rw [Holds, atTuple_map]
  exact hz

omit [Fintype σ] [CharZero F] in
lemma holds_of_good [Fintype ι] {idx : σ → ι} {e : Equations idx}
    (ha : e.Good A) {i : ι} {z : F} (hz : e.value i A z = 0) :
    Holds A (e.P i) z := by
  rw [Holds, atTuple_eq_map]
  rw [← e.eval_poly] at hz
  exact ⟨ha.poly_ne i,hz⟩

lemma valueGap [Fintype ι] (h : Shelf a K D M d B (Nat.card ι)) (idx : σ → ι)
    (hq : 2 ≤ q) (hqd : q^(2 * Nat.card ι + 1) ≤ d) :
    ValueGap idx a K q (exp (-B)) := by
  intro e he A ha b hb P hp ne
  have paths : Paths A (b ∘ (Finite.equivFin ι).symm) d d d := by
    apply paths_of_individual
    have he' := he.weaken (b := d) (by scl only [hq,hqd])
    intro j
    exact widen h.one (he' _).intMv (holds_of_good hb.good (hb.value _))
  have step := (Bi.paths paths h.size h.one h.one
    (show 1 ≤ 3 * M by scl only [h.m1]) (h.start ha)).comp Sum.inr_injective
  rw [Sum.elim_comp_inr] at step
  have fin : Bi b d d d B := (Bi.of_surj (Finite.equivFin ι).symm.surjective step).mono
    le_rfl le_rfl le_rfl (by scl only [h.m1,h.loss])
  obtain ⟨Q,rfl,hQ⟩ := lift_poly hq hqd hp
  rw [eval_map] at ne ⊢
  exact ((log_bounds ne).mp (fin hQ ne)).1

/-- A convenient extra for the derivative lower bound. -/
public lemma value_at_root [Fintype ι] (h : Shelf a K D M d B 2) (ha : A ∈ omega a K)
    {idx : σ → ι} {e : Equations idx} (he : e.Bounded d) (hg : e.Good A)
    {i : ι} {z : F} (hz : e.value i A z = 0)
    {Q : MvPolynomial (Option σ) ℤ} (hf : Fits d Q) (hne : aeval (snoc A z) Q ≠ 0) :
    exp (-B) ≤ ‖aeval (snoc A z) Q‖ := by
  obtain ⟨P,hp,hr⟩ := widen h.one (he i).intMv (holds_of_good hg hz)
  have hd : d^6 ≤ d^12^2 := pow_le_pow_right₀ h.one (by decide)
  have h₁ := Bi.snoc (by scl only [h.size]) h.one h.one (by scl only [h.m1])
    ((h.start ha).mono hd hd (by gcongr; exact zero_le_one.trans h.one) le_rfl) hp hr
  have val := h₁ (f := map (algebraMap ℤ _) Q)
    ((IntMvSize.mvSize _ hf (zero_le_one.trans h.one)).mono le_rfl h.one le_rfl)
  rw [aeval_map_algebraMap] at val
  exact ((log_bounds hne).mp ((val hne).trans (by scl only [h.loss,h.m1]))).1

end Shelf

/-! ## Fitting parameters -/

lemma init {κ : ℝ} {a : σ → F} (sep : Separates a κ K)
    (big : 10 ≤ D) (hc : (Nat.card σ : ℝ) ≤ D) (ha : ∀ i, ‖a i‖ ≤ D)
    (cost : 2*D ≤ K^κ) (small : D^4 ≤ K^(1-κ)) (dec : 4*K^(1-κ) ≤ K)
    {A} (hA : A ∈ omega a K) {P} (hf : Fits D P) :
    (P ≠ 0 → exp (-(2*K^(1-κ))) ≤ ‖aeval A P‖) ∧ ‖aeval A P‖ ≤ exp (2*K^(1-κ)) := by
  obtain ⟨dist,ub⟩ := wiggle big hc (by scl only [dec,small,big]) ha
    (fun i => (dist_le_pi_dist A a i).trans (Metric.mem_ball.mp hA).le) hf
  refine ⟨fun ne => ?_, ub.trans (exp_le_exp.mpr (by scl only [small,big]))⟩
  have lb := sep P ne ((size_of_intMv hf).weaken cost)
  rw [dist_comm, dist_eq_norm] at dist
  have cmp := (norm_sub_norm_le ..).trans dist
  scl only [lb,cmp,dec,small,big]

-- shrink a power before a polynomial loss
lemma deflate (N : ℕ) {β : ℝ} (hb : 0 < β) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ K : ℝ in atTop, (K ^ t)^N ≤ K ^ β := by
  filter_upwards [((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const
    (N : ℝ)).eventually (ge_mem_nhds (by simpa using hb : 0 * (N : ℝ) < β))] with t ht
  filter_upwards [eventually_ge_atTop 1] with K hK
  rw [← rpow_mul_natCast (zero_le_one.trans hK)]
  exact rpow_le_rpow_of_exponent_le hK ht

public lemma fits_shelf (a : σ → F) {κ β : ℝ}
    (hk : κ ∈ Set.Ioo (0 : ℝ) 1) (hb : 1 - κ < β) (n : ℕ) :
    ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ K : ℝ in atTop,
      Separates a κ K → Shelf a K (K ^ η) (2*K^(1-κ)) (K ^ δ) (K ^ β) n := by
  have hpos := sub_pos.mpr hk.2
  obtain ⟨η, ⟨he,hk'⟩,small⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hk.1)).and (deflate 4 hpos)).exists
  obtain ⟨δ, hd, degree⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin)
    |>.and (deflate (cost n) he)).exists
  change 0 < δ at hd
  refine ⟨η,he,δ,hd,?_⟩
  have ev : ∀ᶠ K : ℝ in atTop,
      2*K^η ≤ K^κ ∧ 4*K^(1-κ) ≤ K ∧ 1 ≤ 2*K^(1-κ) ∧
      3^(n+2) * (2*K^(1-κ)) ≤ K^β := by
    scl only [hk',hk.1,hpos,hb]
  have large c := (tendsto_rpow_atTop he).eventually (eventually_ge_atTop c)
  filter_upwards [ev, small, degree, large 10, large (Nat.card σ), large ‖a‖,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (Nat.card σ + n + (2:ℝ)))]
    with K ⟨cost_,dec,m1,loss⟩ sm deg big card ha size sep
  exact
    ⟨fun {_} hA {_} ne f => (init sep big card
        (fun i => (norm_le_pi_norm a i).trans ha) cost_ sm dec hA f).1 ne,
      fun {_} hA {_} f => (init sep big card
        (fun i => (norm_le_pi_norm a i).trans ha) cost_ sm dec hA f).2,
      m1,size,deg,loss⟩

lemma gaps [CharZero F] : GapsAt F := by
  intro σ _ a κ hk β hb ι _ idx
  obtain ⟨η, -, t, ht, ev⟩ := fits_shelf a hk hb.1 (Nat.card ι)
  obtain ⟨δ, hd, er, ev'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    ((deflate (2 * Nat.card (Option σ) + 1) ht).and (deflate (2 * Nat.card ι + 1) ht))).exists
  refine ⟨δ,hd,?_⟩
  filter_upwards [ev, er, ev',
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 2)] with K h er ev' hq sep
  exact ⟨(h sep).rootGap hq er, (h sep).valueGap idx hq ev'⟩

end Heights

public theorem Gaps.of_prerequisites : Gaps := ⟨Heights.gaps, fun _ _ => Heights.gaps⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

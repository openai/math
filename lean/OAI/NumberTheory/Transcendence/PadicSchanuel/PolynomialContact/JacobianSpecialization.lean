module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.TraceEstimates.JetRankTests
public import OAI.NumberTheory.Transcendence.PadicSchanuel.PolynomialContact.Statement
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.ArchimedeanReference
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets.Specialization

import OAI.RingTheory.JetDerivatives
import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ResidueScales
import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.Schanuel.Places.Height

/-!
# Specializing the contact Jacobian

A Jacobian minor witnessing the tangent rank bound can be expressed using
Euler derivatives. Its degree and coefficient norm remain controlled, so a
height estimate gives a lower bound on its nonzero value at the reference
embedding. The minor remains nonzero after specialization of the jets,
which preserves the tangent dimension bound.
-/

noncomputable section

open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.BoundedJacobianSystem

open OAI.NumberTheory.Transcendence.Schanuel Filter MvPolynomial
open scoped MvPolynomialNorm

/-! ## Height bound -/

section Height

variable {ι : Type*}

open Places

private lemma local_bound (v : Place) (p : MvPolynomial ι ℤ) (x : ι → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hx : ∀ i, v.abv (x i) ≤ Real.exp B) :
    v.abv (aeval x p) ≤
      Real.exp (v.a * Real.log (1 + ‖p‖) + p.totalDegree * B) := by
  have eb := Real.one_le_exp_iff.mpr hB
  cases v with
  | arch σ =>
    rw [Place.a_arch, one_mul, Real.exp_add, Real.exp_log (by positivity),
      Real.exp_nat_mul, Place.abv_arch]
    change ‖((σ.toAlgHom.restrictScalars ℤ).comp (aeval x)) p‖ ≤ _
    rw [MvPolynomial.comp_aeval, aeval_def]
    refine (norm_eval₂Hom_le_pow (by simp [Int.norm_eq_abs]) eb hx p).trans ?_
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  | fin w =>
    rw [Place.a_fin, zero_mul, zero_add, aeval_def, eval₂_eq]
    refine ((Place.fin w).sum_le (r := p.totalDegree * B) ?_).trans (by simp)
    intro d hd
    rw [map_mul, map_prod]
    have hcoeff := (Place.fin w).int_le (p.coeff d)
    rw [Place.abv_fin, Place.a_fin, zero_mul, Real.exp_zero] at hcoeff
    refine (mul_le_of_le_one_left
      (Finset.prod_nonneg fun _ _ => (Place.fin w).abv.nonneg _) hcoeff).trans ?_
    simp_rw [map_pow]
    refine (Finset.prod_le_prod₀ (fun i _ => pow_nonneg ((Place.fin w).abv.nonneg _) _)
      (fun i _ => pow_le_pow_left₀ ((Place.fin w).abv.nonneg _) (hx i) (d i))).trans ?_
    rw [Finset.prod_pow_eq_pow_sum, Real.exp_nat_mul]
    exact pow_le_pow_right₀ eb (le_totalDegree hd)

/-- Height bound for evaluating an integer polynomial at a tuple. -/
public lemma height_bound [Fintype ι] (μ : Law) (p : MvPolynomial ι ℤ) (x : ι → ℂ) :
    μ.h (aeval x p) ≤ Real.log (1 + ‖p‖) + p.totalDegree * ∑ i, μ.h (x i) := by
  let B (v : Place) := ∑ i, max (v.log (x i)) 0
  have hn v : 0 ≤ B v := Finset.sum_nonneg fun _ _ => le_max_right ..
  have hb : Light B := .sum _ fun _ _ => .max (.log _) .zero
  let r (v : Place) := v.a * Real.log (1 + ‖p‖) + p.totalDegree * B v
  have hr : Light r := .add (.mul_const .a _) (hb.const_mul _)
  have hrn v : 0 ≤ r v :=
    add_nonneg (mul_nonneg v.a_nonneg (Real.log_nonneg
      (le_add_of_nonneg_right (norm_nonneg _)))) (mul_nonneg (Nat.cast_nonneg _) (hn v))
  have h v : v.abv (aeval x p) ≤ Real.exp (r v) :=
    local_bound v p x _ (hn v) fun i =>
      (v.le_exp_max_log _).trans (Real.exp_le_exp.mpr (Finset.single_le_sum
        (f := fun i => max (v.log (x i)) 0) (fun _ _ => le_max_right ..) (Finset.mem_univ i)))
  simpa [r, B, Law.h, mean_add, mean_mul_const, mean_const_mul, mean_sum] using μ.h_le hr hrn h

end Height

/-! ## Growth bounds for Euler Jacobian minors -/

section Cost

variable {ι : Type*} {I : Type} {c : GrowthScale I}

private def eulerDerivative (f : MvPolynomial ι ℤ) (j : ι) : MvPolynomial ι ℤ :=
  pderiv j f * X j

private lemma eulerDerivative_bounds (f : MvPolynomial ι ℤ) (j : ι) :
    (eulerDerivative f j).totalDegree ≤ f.totalDegree ∧
    ‖eulerDerivative f j‖ ≤ f.totalDegree * ‖f‖ := by
  have e : eulerDerivative f j = ∑ d ∈ f.support, d j • monomial d (f.coeff d) := by
    rw [eulerDerivative, mul_comm]
    conv => lhs; rw [f.as_sum, map_sum, Finset.mul_sum]
    simp only [X_mul_pderiv_monomial]
  rw [e]
  constructor
  · exact totalDegree_finsetSum_le fun d hd =>
      (totalDegree_smul_le ..).trans ((totalDegree_monomial_le ..).trans (le_totalDegree hd))
  · refine (norm_sum_le ..).trans ?_
    rw [MvPolynomial.norm_eq_sum f, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => norm_nsmul_le.trans ?_
    rw [norm_monomial]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Finsupp.le_degree j d).trans (degree_le_totalDegree hd)))
      (norm_nonneg _)

private lemma eulerDerivative_rate {f : I → MvPolynomial ι ℤ}
    (h : c.PolynomialBounds f 0) (j : ι) :
    c.PolynomialBounds (fun i => eulerDerivative (f i) j) 0 where
  degree := h.degree.of_le (.of_forall fun _ =>
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (eulerDerivative_bounds _ _).1⟩)
  size := (h.degree.poly.expRate.mul h.size.norm).of_bound
    (.of_forall fun _ => (eulerDerivative_bounds _ _).2)

variable {J : Type*}

/-- The matrix of Euler derivatives of a family of polynomials. -/
private def eulerJacobian (f : J → MvPolynomial ι ℤ) :
    Matrix J ι (MvPolynomial ι ℤ) :=
  Matrix.of fun j => eulerDerivative (f j)

private lemma minor_rate {f : I → J → MvPolynomial ι ℤ}
    (h : ∀ j, c.PolynomialBounds (fun i => f i j) 0)
    {l : ℕ} (a : Fin l → J) (b : Fin l → ι) :
    c.PolynomialBounds (fun i => ((eulerJacobian (f i)).submatrix a b).det) 0 := by
  simp only [Matrix.det_apply']
  apply GrowthScale.polynomialBounds_sum
  intro σ _
  refine (c.polynomialBounds_const _ le_rfl).mul ?_
  refine GrowthScale.polynomialBounds_prod le_rfl fun j _ => ?_
  exact eulerDerivative_rate (h (a (σ j))) (b j)

private lemma eval_height_subpower [Fintype ι] (μ : I → Places.Law) {x : I → ι → ℂ}
    (hx : ∀ j, c.Sub (fun i => (μ i).h (x i j)))
    {p : I → MvPolynomial ι ℤ} (hp : c.PolynomialBounds p 0) :
    c.Sub (fun i => (μ i).h (aeval (x i) (p i))) := by
  have h : c.Sub (fun i => ∑ j, (μ i).h (x i j)) :=
    GrowthScale.rate_sum fun j _ => hx j
  exact (hp.size.size.add (hp.degree.mul_sub h)).of_le (.of_forall fun i =>
    ⟨(μ i).h_nonneg _, height_bound ..⟩)

end Cost

/-! ## Selecting the minor -/

section Select

variable {ι J : Type*}

private lemma eulerJacobian_rank [Fintype ι] (f : J → MvPolynomial ι ℤ)
    (x : ι → ℂ) (hx : ∀ i, x i ≠ 0) :
    ((eulerJacobian f).map (aeval x)).rank = (jacobian f x).rank := by
  classical
  have : (eulerJacobian f).map (aeval x) = jacobian f x * Matrix.diagonal x := by
    ext j c
    simp [eulerJacobian, eulerDerivative, jacobian]
  rw [this]
  apply Matrix.rank_mul_eq_left_of_isUnit_det
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hx i)

private lemma select [Fintype ι] [Fintype J]
    {I : Type*} {U : Ultrafilter I}
    (f : I → J → MvPolynomial ι ℤ)
    (x : I → ι → ℂ) (hx : ∀ i c, x i c ≠ 0)
    (l : ℕ) (hl : ∀ᶠ i in U, l ≤ (jacobian (f i) (x i)).rank) :
    ∃ (a : Fin l → J) (b : Fin l → ι), ∀ᶠ i in U,
      aeval (x i) (((eulerJacobian (f i)).submatrix a b).det) ≠ 0 := by
  simp only [← Ultrafilter.eventually_exists_iff]
  filter_upwards [hl] with i hi
  rw [← eulerJacobian_rank _ _ (hx i), Matrix.le_rank_iff_minor] at hi
  obtain ⟨a,b,h⟩ := hi
  refine ⟨a,b,?_⟩
  rw [AlgHom.map_det]
  exact h

end Select

/-! ## Linear coefficients at the selected minor -/

section Lin

variable {ι J : Type*}

private lemma arch_aeval (σ : Places.Arch) (x : ι → ℂ)
    (p : MvPolynomial ι ℤ) :
    σ (aeval x p) = aeval (fun c => σ (x c)) p := by
  change ((σ.toAlgHom.restrictScalars ℤ).comp (aeval x)) p = _
  rw [MvPolynomial.comp_aeval]
  rfl

private lemma minor_lin
    (f : J → MvPolynomial ι ℤ) (x : ι → ℂ)
    {m : ℕ} (hm : 1 ≤ m) (τ : ℂ)
    {l : ℕ} (a : Fin l → J) (b : Fin l → ι) :
    ((Matrix.of fun j => Jet.linearCoeffs (aeval (Jet.expCoordinate m τ x) (f j))).submatrix a b).det =
      τ ^ l * aeval x (((eulerJacobian f).submatrix a b).det) := by
  have e :
      (Matrix.of fun j => Jet.linearCoeffs (aeval (Jet.expCoordinate m τ x) (f j))).submatrix a b =
      τ • (aeval x).mapMatrix ((eulerJacobian f).submatrix a b) := by
    ext j c
    change Jet.linearCoeffs (aeval (Jet.expCoordinate m τ x) (f (a j))) (b c) =
      τ * aeval x (pderiv (b c) (f (a j)) * X (b c))
    rw [Jet.linearCoeffs_aeval_expCoordinate _ _ hm, map_mul, aeval_X]
    ring
  rw [e, Matrix.det_smul, Fintype.card_fin, AlgHom.map_det]

end Lin

/-! ## Determinants and reduction -/

open MovingFlags LocalJets

private lemma det_maps
    {I F : Type*} {U : Ultrafilter I} [Field F]
    {v : RZ.Place (UltraGerm U ℂ) F}
    {J : Type*} [Fintype J] [DecidableEq J]
    (M : I → Matrix J J ℂ) (N : Matrix J J F)
    (h : ∀ i j, MapsSeq v (fun k => M k i j) (N i j)) :
    MapsSeq v (fun k => (M k).det) N.det := by
  let A : Matrix J J (sequenceRing v) :=
    Matrix.of fun i j => ⟨_, (h i j).mem⟩
  have e : (sequenceResidue v).mapMatrix A = N :=
    Matrix.ext fun i j => (maps_sequenceResidue v (A i j)).unique (h i j)
  rw [← e, ← RingHom.map_det]
  refine (maps_sequenceResidue v A.det).congr (.of_forall fun k => ?_)
  change sequenceEval v k A.det = ((sequenceEval v k).mapMatrix A).det
  exact RingHom.map_det ..

/-! ## Nonvanishing after specialization -/

open Calibration

variable [StateSpace.Facts] {p n L d : ℕ} [Fact p.Prime] {D : IntegralScale}
variable {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {A : Preset B}
variable {s : MeasurementStage (P.job d)} (F : Sprite A s)

private lemma reference_eval_lower
    {q : ℕ → MvPolynomial (Coord n) ℤ}
    (hq : D.clock.PolynomialBounds q 0)
    (hne : ∀ᶠ k in D.U, aeval (P.b k) (q k) ≠ 0)
    (hs : 0 < s.s) :
    ∀ᶠ i in s.f.V, Real.exp (-(s.clock.k i ^ s.s)) ≤
      ‖aeval ((F.torusCenters i).x false) (q (s.f.n i))‖ := by
  let x k := aeval (P.b k) (q k)
  have mem k : x k ∈ Algebra.adjoin ℤ (Set.range (P.b k)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_,rfl⟩
  have nom := F.easy.nominal F.drifts x (.of_forall mem) _ (half_pos hs)
  have ht : D.clock.Sub (fun k => (P.μ k).h (x k)) :=
    eval_height_subpower _ P.b_height hq
  have bd : ∀ᶠ k in D.U,
      D.clock.k k ^ (s.s/2) * (1 + (P.μ k).h (x k)) ≤ D.clock.k k ^ s.s :=
    ((D.clock.kpow_rate _).mul_sub ((D.clock.sub_const 1).add ht)).le (half_lt_self hs)
  filter_upwards [nom, s.f.tendsto.eventually hne, s.f.tendsto.eventually bd] with i hn hx hb
  have hsx : F.σ i (x (s.f.n i)) ≠ 0 := (map_ne_zero ..).mpr hx
  change _ ≤ ‖aeval (fun c => F.σ i (P.b (s.f.n i) c)) _‖
  rw [← arch_aeval]
  exact (Real.exp_le_exp.mpr (abs_le.mp (hn.trans hb)).1).trans_eq
    (Real.exp_log (norm_pos_iff.mpr hsx))

private lemma specialized_minor_ne_zero {J : Type} {f : ℕ → J → MvPolynomial (Coord n) ℤ}
    (hcomplexity : ∀ j, D.clock.PolynomialBounds (fun k => f k j) 0)
    {m : ℕ} (hm : 1 ≤ m)
    {G : J → Jet (Coord n) m (ModerateResidueField s.S)}
    (hg : ∀ j e, MapsSeq (moderatePlace s.S)
      (fun i => Jet.coeff e (aeval (Jet.expCoordinate m tatePeriod ((F.torusCenters i).x false))
          (f (s.f.n i) j)))
      (Jet.coeff e (G j)))
    {l : ℕ} {a : Fin l → J} {b : Fin l → Coord n}
    (hne : ∀ᶠ k in D.U, aeval (P.b k) (((eulerJacobian (f k)).submatrix a b).det) ≠ 0) :
    ((Matrix.of fun j => Jet.linearCoeffs (G j)).submatrix a b).det ≠ 0 := by
  let M i := Matrix.of fun j => Jet.linearCoeffs (aeval
    (Jet.expCoordinate m tatePeriod ((F.torusCenters i).x false)) (f (s.f.n i) j))
  have hr : RankEstimates.ResidueScale s.clock s.s s.S :=
    RankEstimates.ResidueScale.bottom s.s_mem s.S_eq
  refine hr.ne_zero (det_maps (fun i => (M i).submatrix a b) _
    (fun j c => hg (a j) (Finsupp.single (b c) 1))) zero_lt_one ?_
  have hτ : 1 ≤ ‖tatePeriod‖ := by
    simp [tatePeriod, abs_of_pos Real.pi_pos]
    linarith only [Real.two_le_pi]
  filter_upwards [reference_eval_lower F (minor_rate hcomplexity a b) hne hr.pos] with i hi
  rw [one_mul, minor_lin _ _ hm, norm_mul, norm_pow]
  exact hi.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hτ))

/-- The jets obtained by coefficientwise specialization of the equations
vanish at the center and retain the tangent dimension bound.
-/
public lemma specialize_jets
    (S : BoundedJacobianSystem D.clock P.h P.b)
    (F : Sprite A s)
    (m : ℕ) (G : Fin S.w → Jet (Coord n) m (ModerateResidueField s.S))
    (hg : ∀ j e, MapsSeq (moderatePlace s.S)
      (fun i => Jet.coeff e (aeval (Jet.expCoordinate m tatePeriod ((F.torusCenters i).x false))
          (S.f (s.f.n i) j)))
      (Jet.coeff e (G j))) :
    Jet.HasTangentCorankBound (P.h - 1) G where
  vanish j := by
    rw [← Jet.coeff_zero]
    refine (hg j 0).unique ((MapsSeq.zero _).congr ?_)
    filter_upwards [s.f.tendsto.eventually S.vanish] with i hi
    rw [Jet.coeff_zero, Jet.constant_aeval_expCoordinate]
    change 0 = aeval (fun c => F.σ i (P.b (s.f.n i) c)) _
    rw [← arch_aeval, hi j, map_zero]
  dim hm := by
    obtain ⟨a,b,h⟩ := select S.f P.b P.b_ne
      (Fintype.card (Coord n) - (P.h - 1))
      (S.high.mono fun _ => Nat.sub_le_iff_le_add.mpr)
    rw [← Nat.sub_le_iff_le_add, Matrix.le_rank_iff_minor]
    exact ⟨a, b, specialized_minor_ne_zero F (fun j => ⟨S.degree j, S.size j⟩) hm hg h⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.BoundedJacobianSystem

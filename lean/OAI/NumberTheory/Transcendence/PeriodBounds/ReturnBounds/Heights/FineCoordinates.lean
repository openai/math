module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Bounds
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Gap
public import Mathlib.Algebra.MvPolynomial.PDeriv
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ScaleArithmetic
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Scale
import all OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.GapTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.EquationCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ScalarBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.PolynomialRescaling
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.PolydiskBound
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Branch
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.RootBounds
import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonSheetHeight
import OAI.Analysis.Nash.AlgebraicBranch
import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth
import OAI.Analysis.Nash.ClosestRoot
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootDerivatives
import all OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.HenselTransport
import all OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.AlgebraicApproximation

-- For start/base/holds_of_good.

-- Reuse hidden work: deform (Hensel lift) and jet_size (iterated
-- partials integer coefficient and degree estimates).

/-!
# Fine coordinates

Find analytically varying roots of inhomogeneous equations,
near a prescribed center which is approximately a root.
Complex and p-adic; in the latter case in the multivariate
Tate algebra.

Both proofs use the root gap machinery of `GapsProof` (but not
its end result). At a point, find a root by splitting a polynomial
of known tiny value, whose leading coefficient is controlled from
below by separation. For complex coordinates we need
an analytic family; apply Sidereal separation together
with implicit functions. For p-adic coordinates use Hensel to lift the
root at the center to an element of the Tate algebra; the derivative
is nonzero by relative primality, hence under control by our gaps.

This builds on the proof of the return bounds. Based on and modifying
parts of OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Open,
OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.Transport (also uses OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Pair),
Shared.MvTate.Powers.

use rotorBounds here too (moved in from RotorProof,
itself adapting GapsProof and former Ready.jet here).
Use ClosestRoot for simple roots instead of repeated-root generality,
adapting also OAI.NumberTheory.Transcendence.IteratedPeriods.N.Sheets.ExtendProof;
also drawing on OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLift.Kindle, OAI.NumberTheory.Transcendence.IteratedPeriods.Nash.Branch.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace Heights

open Filter Real MvPolynomial Arith Elim
open OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap (Fits)
open scoped _root_.Topology

variable {F σ ι : Type}

-- Also for later sampling, where need higher iterates.
public lemma fits_jet {d : ℝ} {P : MvPolynomial σ ℤ}
    (i : σ) (h : Fits d P) (d1 : 1 ≤ d)
    {k : ℕ} (hk : k ≤ d) :
    Fits (2*d^2) ((pderiv i)^[k] P) :=
  OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.jet_size i h d1 hk

/-! ## Derivative estimate -/

open Dioph in
lemma rotorBounds {F σ ι : Type} [NontriviallyNormedField F] [CharZero F]
    [Fintype σ] [Fintype ι]
    {K D M d B q : ℝ} {a : σ → F} {idx : σ → ι} {e : Equations idx}
    (h : Shelf a K D M d B 2)
    (hq : 1 ≤ q) (he : e.Bounded q) (hq' : 2 * q ^ 2 ≤ d)
    (hg : e.Good a) {i : ι} {z : F} (hz : e.value i a z = 0) :
    let v := aeval (snoc a z) (pderiv none (e.P i))
    ‖z‖ ≤ exp B ∧ exp (-B) ≤ ‖v‖ ∧ ‖v‖ ≤ exp B := by
  have ha : a ∈ omega a K := Metric.mem_ball_self (exp_pos _)
  have hd := he.weaken (show q ≤ d by scl only [hq,hq'])
  obtain ⟨P,hp,hr⟩ := Shelf.widen h.one (hd i).intMv (Shelf.holds_of_good hg hz)
  constructor
  · by_cases hne : z = 0
    · simp [hne, (exp_pos B).le]
    have : Algebra.IsAlgebraic ℚ ↥(algebraicClosure ℚ F) := algebraicClosure.isAlgebraic ..
    exact ((log_bounds hne).mp ((holds_cost hr hne (M := 3 * M) (by scl only [h.m1])
      (fun j => h.base ha (hp.optionCoeff j))).trans (by scl only [h.m1, h.loss]))).2
  let Q := pderiv none (e.P i)
  have hf : Fits d Q := by
    have fit := fits_jet none (he i).intMv hq (k := 1) (by simpa using hq)
    rw [Function.iterate_one] at fit
    exact fit.inc hq'
  have hne : aeval (snoc a z) Q ≠ 0 := hg.ne_pderiv hz
  have hd : d^6 ≤ d^12^2 := pow_le_pow_right₀ h.one (by decide)
  have h₁ := Bi.snoc (by scl only [h.size]) h.one h.one (by scl only [h.m1])
    ((h.start ha).mono hd hd (by gcongr; exact zero_le_one.trans h.one) le_rfl) hp hr
  have v := h₁ (f := MvPolynomial.map (algebraMap ℤ _) Q)
    ((IntMvSize.mvSize _ hf (zero_le_one.trans h.one)).mono le_rfl h.one le_rfl)
  rw [aeval_map_algebraMap] at v
  exact (log_bounds hne).mp ((v hne).trans (by scl only [h.loss,h.m1]))

/-! ## Hensel -/

section
open IsUltrametricDist
open OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.Transport
variable [NontriviallyNormedField F]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
  [CompleteSpace R] [NormedAlgebra F R]
local notation "j" => algebraMap F R

/-- Hensel lift into a Banach algebra, coordinates bounded by 1.
Adapted from PF `bridge`. Lift using the ring S of elements of norm
≤ 1: the criterion there is divisibility (by c times the derivative
squared), which we can check numerically since dividing through by
a scalar. -/
lemma hensel_one (P : MvPolynomial (Option σ) ℤ) (a : σ → F) (b : σ → R) (x c d : F)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (cz : 0 < ‖c‖) (hc : ‖c‖ < 1) (dz : 0 < ‖d‖)
    (root : aeval (snoc a x) P = 0)
    (der : aeval (snoc a x) (pderiv none P) = d)
    (near : ∀ i, dist (b i) (j (a i)) ≤ ‖c * d^2‖) :
    ∃ y : R, aeval (snoc b y) P = 0 ∧ dist y (j x) ≤ ‖c‖ := by
  let S : Subring R := {
    carrier := {f | ‖f‖ ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := fun h g => (norm_add_le_max ..).trans (max_le h g)
    neg_mem' := fun h => (norm_neg _).le.trans h
    mul_mem' := fun h g => (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans g) }
  have : CompleteSpace S := (isClosed_le continuous_norm continuous_const).completeSpace_coe
  let A i : S := ⟨j (a i), (norm_algebraMap' _ _).le.trans (ha i)⟩
  let B i : S := ⟨b i, hb i⟩
  let X₀ : S := ⟨j x, (norm_algebraMap' _ _).le.trans hx⟩
  let e : S := ⟨j c, (norm_algebraMap' _ _).le.trans hc.le⟩
  let f := S.subtype
  have cast (g : Polynomial (MvPolynomial σ ℤ)) :
      f ((g.map (poly A)).eval X₀) = j ((g.map (poly a)).eval x) := by
    rw [← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply,
      Polynomial.map_map, Polynomial.map_map,
      comp_poly f (A := A) (B := j ∘ a) (fun _ => rfl),
      comp_poly j (A := a) (B := j ∘ a) (fun _ => rfl)]
    rfl
  let Q := optionEquivLeft ℤ σ P
  rw [← eval_atTuple, OAI.NumberTheory.Transcendence.Arith.atTuple_pderiv_none,
    atTuple_eq_map, Polynomial.derivative_map] at der
  rw [← eval_atTuple, atTuple_eq_map] at root
  change ((Polynomial.derivative Q).map (poly a)).eval x = d at der
  change (Q.map (poly a)).eval x = 0 at root
  have inj : Function.Injective f := Subtype.val_injective
  have pos : 0 < ‖c * d^2‖ := by rw [norm_mul,norm_pow]; positivity
  obtain ⟨z,hz,u,hu⟩ := deform (fun (z : S) => z.2) Q A B X₀ e
    ((norm_algebraMap' R _).trans_lt hc)
    (inj (by rw [cast,root,map_zero,map_zero])) (fun i => by
      let w := (c * d^2)⁻¹ • (b i - j (a i))
      have hw : ‖w‖ ≤ 1 := by
        unfold w
        rw [norm_smul, norm_inv, inv_mul_le_iff₀ pos, mul_one, ← dist_eq_norm]
        exact near i
      refine ⟨⟨w,hw⟩, inj ?_⟩
      rw [map_sub,map_mul,map_mul,map_pow,cast,der]
      change b i - j (a i) = j c * (j d)^2 * w
      rw [← map_pow, ← map_mul, ← Algebra.smul_def, smul_inv_smul₀ (norm_pos_iff.mp pos)])
  refine ⟨f z, ?_, ?_⟩
  · apply_fun f at hz
    rw [← Polynomial.eval_map_apply, Polynomial.map_map,
      comp_poly f (A := B) (B := b) (fun _ => rfl),
      map_zero, Polynomial.eval_map] at hz
    exact (OAI.Analysis.Nash.IsAlgGerm.eval₂_option b (f z) P).symm.trans hz
  · apply_fun f at hu
    rw [map_sub, map_mul] at hu
    rw [dist_eq_norm, show f z - j x = _ from hu]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right
      (norm_nonneg _) u.2).trans (norm_algebraMap' _ _).le)

/-- After scaling all coordinates by t (small to guarantee coordinates
≤ 1; not so small as to break the derivative bound). -/
lemma hensel [Fintype σ] [CharZero F] [IsAlgClosed F]
    (P : MvPolynomial (Option σ) ℤ) (a : σ → F) (b : σ → R) (x : F)
    {L K : ℝ} (t : ℤ) (hL : 1 ≤ L) (hK : 100*L ≤ K) (tone : ‖(t : F)‖ ≤ 1)
    (tsize : exp (-L) ≤ ‖(t : F)‖^(P.totalDegree + 1))
    (ha : ∀ i, ‖(t : F)‖ * ‖a i‖ ≤ 1) (hx : ‖(t : F)‖ * ‖x‖ ≤ 1)
    (root : aeval (snoc a x) P = 0)
    (der : exp (-L) ≤ ‖aeval (snoc a x) (pderiv none P)‖)
    (near : ∀ i, dist (b i) (j (a i)) ≤ exp (-K)) :
    ∃ y : R, aeval (snoc b y) P = 0 ∧ dist y (j x) ≤ exp (-L) := by
  have low : exp (-L) ≤ ‖(t : F)‖ := tsize.trans (pow_le_of_le_one
    (norm_nonneg _) tone (Nat.succ_ne_zero _))
  have tn : 0 < ‖(t : F)‖ := (exp_pos _).trans_le low
  have nz := norm_pos_iff.mp tn
  have ne := Int.cast_ne_zero.mp nz
  obtain ⟨_, ⟨cp,cl,c,rfl⟩,cb⟩ := ((Curves.DiskEstimates.frequently_norm F
    (exp_pos (-(2*L)))).and_eventually (le_mem_nhds
      (show exp (-(3*L)) < exp (-(2*L)) from exp_lt_exp.mpr (by linarith)))).exists
  let Q := down t P
  let A i := (t : F) * a i
  let z := (t : F) * x
  let B i := (t : F) • b i
  have eq : snoc A z = (fun i => algebraMap ℤ F t * snoc a x i) := by
    simp only [eq_intCast]
    ext (_|_) <;> rfl
  have root' : aeval (snoc A z) Q = 0 := by
    unfold Q
    rw [eq, aeval_down ne,root,mul_zero]
  let d := aeval (snoc A z) (pderiv none Q)
  have deq := deriv_down ne P none (snoc a x)
  rw [← eq, eq_intCast] at deq
  have dl : exp (-(2*L)) ≤ ‖d‖ := by
    refine le_trans ?_ (mul_le_of_le_one_left (norm_nonneg _) tone)
    unfold d Q
    rw [← norm_mul,deq,norm_mul,norm_pow,two_mul,neg_add,exp_add]
    exact mul_le_mul (tsize.trans (pow_le_pow_of_le_one (norm_nonneg _) tone (by omega))) der
      (exp_pos _).le (by positivity)
  have smallA i : ‖A i‖ ≤ 1 := (norm_mul ..).trans_le (ha i)
  have close i : dist (B i) (j (A i)) ≤ exp (-K) := by
    unfold A B
    rw [map_mul, ← Algebra.smul_def,dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg tone).trans (near i)
  have smallB i : ‖B i‖ ≤ 1 := by
    rw [← dist_zero_right]
    refine (_root_.dist_triangle_max (B i) (j (A i)) 0).trans (max_le ((close i).trans ?_) ?_)
    · exact exp_le_one_iff.mpr (by linarith)
    · rw [dist_zero_right, norm_algebraMap']
      exact smallA i
  obtain ⟨w,rootB,distB⟩ := hensel_one Q A B z c d smallA smallB ((norm_mul ..).trans_le hx)
    cp (cl.trans_le (exp_le_one_iff.mpr (by linarith))) ((exp_pos _).trans_le dl)
    root' rfl (fun i => (close i).trans (by rw [norm_mul,norm_pow]; scl only [dl,cb,hL,hK]))
  let y := (t : F)⁻¹ • w
  have blow : (t : F) • y = w := smul_inv_smul₀ nz w
  refine ⟨y, ?_, ?_⟩
  · have eqB : snoc B w = fun i => algebraMap ℤ R t * snoc b y i := by
      funext i
      rw [eq_intCast, ← map_intCast j, ← Algebra.smul_def, ← blow]
      cases i <;> rfl
    unfold Q at rootB
    rw [eqB,aeval_down ne,eq_intCast,← map_intCast j,
      ← map_pow,← Algebra.smul_def] at rootB
    exact (smul_eq_zero.mp rootB).resolve_left (pow_ne_zero _ nz)
  · unfold z at distB
    rw [← blow,map_mul, ← Algebra.smul_def,dist_eq_norm,← smul_sub,norm_smul,
      ← dist_eq_norm] at distB
    scl only [low,cl,distB]

omit [IsUltrametricDist R] in
lemma unit_near {x : F} {y : R} (h : dist y (j x) < ‖x‖) : IsUnit y := by
  let u := Units.mk0 x (norm_pos_iff.mp (dist_nonneg.trans_lt h))
  refine ⟨Units.ofNearby (u.map j) y ?_, rfl⟩
  change ‖y - j x‖ < ‖j (x⁻¹)‖⁻¹
  rw [← dist_eq_norm,norm_algebraMap',norm_inv,inv_inv]
  exact h

end

/-! ## Launch conditions -/

variable [Fintype σ] [Fintype ι] {idx : σ → ι} {e : Equations idx}
  {K L q D M d B : ℝ}

variable [NontriviallyNormedField F]

/-- All we need. q bounds costs, and is large, but not too large.
Equation values at center are tiny to log-scale 100 q L; we'll
get final precision L. -/
structure Ready (x : ι → F) (e : Equations idx) (K L q D M d B : ℝ) : Prop where
  size : e.Bounded q
  fresh : e.Fresh
  shelf : Shelf (x ∘ idx) K D M d B 2
  tiny (i : ι) : ‖e.value i (x ∘ idx) (x i)‖ ≤ exp (-(100*q*L))
  big : 10 ≤ q
  vars : (Nat.card σ : ℝ) + 1 ≤ q
  coords : (Nat.card ι : ℝ) ≤ q
  norm : ‖x‖ ≤ q
  small : q^40 ≤ d
  loss : q^40 ≤ M
  precision : 2*B ≤ L
  budget : 100*q*L ≤ K

namespace Ready

variable {x : ι → F} (h : Ready x e K L q D M d B)
include h

lemma cash : M ≤ L := by scl only [h.precision,h.shelf.loss,h.shelf.m1]

lemma large : 1 ≤ L := h.shelf.m1.trans h.cash

lemma plenty : 100*L ≤ K := by scl only [h.budget,h.big,h.large]

lemma range : q ≤ d := by scl only [h.small,h.big]

lemma discr_size : Fits (q^8) e.D :=
  (h.size.size_D h.big (by linarith only [h.vars]) h.coords).intMv

lemma discr {A} (ha : A ∈ omega (x ∘ idx) K) :
    exp (-M) ≤ ‖aeval A e.D‖ :=
  h.shelf.gap ha h.fresh.ne_D
    (h.discr_size.inc (by scl only [h.small,h.big,h.shelf.deg]))

lemma good {A} (ha : A ∈ omega (x ∘ idx) K) : e.Good A :=
  (norm_pos_iff.mp ((exp_pos _).trans_le (h.discr ha))).isUnit

lemma small_value {A} (ha : A ∈ omega (x ∘ idx) K) (i : ι) :
    ‖e.value i A (x i)‖ < exp (-(M + q*L)) := by
  have dist : dist (e.value i A (x i)) (e.value i (x ∘ idx) (x i)) ≤ exp (q^4 - K) := by
    apply (wiggle h.big _ _ _ _ (h.size i).intMv).1
    · simpa [Nat.card_eq_fintype_card] using h.vars
    · scl only [h.plenty,h.large]
    · rintro (_|_)
      · exact (norm_le_pi_norm x i).trans h.norm
      · exact (norm_le_pi_norm x _).trans h.norm
    · rintro (_|j)
      · exact (dist_self _).trans_le (exp_pos _).le
      · exact (dist_le_pi_dist A (x ∘ idx) j).trans (Metric.mem_ball.mp ha).le
  have norm : ‖e.value i A (x i)‖ - ‖e.value i (x ∘ idx) (x i)‖ ≤ exp (q^4 - K) := by
    rw [dist_eq_norm] at dist
    exact (norm_sub_norm_le ..).trans dist
  scl only [norm, h.tiny i, h.big, h.budget, h.loss, h.cash]

lemma near [IsAlgClosed F] {A} (ha : A ∈ omega (x ∘ idx) K) (i : ι) :
    ∃ z, e.value i A z = 0 ∧ dist z (x i) < exp (-L) := by
  have lc : exp (-M) ≤ ‖(e.poly i A).leadingCoeff‖ := by
    have nz := ((h.good ha).leadingCoeff i).ne_zero
    rw [Polynomial.leadingCoeff, Equations.poly, Polynomial.coeff_map] at nz ⊢
    exact h.shelf.gap ha (fun eq => nz (by rw [eq,map_zero]))
      ((OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Fits.inc (h.size i).intMv (h.range.trans h.shelf.deg)).optionCoeff _)
  obtain ⟨z,hz,dist⟩ := near_root (e.poly i A) (x i) (zero_le_one.trans h.large)
    (d := q) (by rw [(h.good ha).natDegree]; exact h.size.low_deg i) lc
    (by rw [e.eval_poly]; exact h.small_value ha i)
  exact ⟨z, by rw [← e.eval_poly]; exact hz, (dist_comm ..).trans_lt dist⟩

omit h

lemma complex {x : ι → ℂ} (h : Ready x e K L q D M d B) :
    CoordsComplex x e K (exp (-L)) := by
  choose! w root near using fun (A) (ha : A ∈ omega (x ∘ idx) K) (i) => h.near ha i
  refine ⟨w, ?_, fun A ha => ⟨⟨h.good ha,root A ha⟩,
    (dist_eq_norm ..).symm.trans_le
      ((dist_pi_le_iff (exp_pos _).le).mpr (fun i => (near A ha i).le))⟩⟩
  intro A ha
  refine AnalyticAt.pi (f := fun i A => w A i) fun i => ?_
  have nb := Metric.isOpen_ball.mem_nhds ha
  -- Simple-root case: use a local analytic branch.
  -- Show it agrees locally by separation within the little ball.
  let x₀ := w A i
  let f (p : (σ → ℂ) × ℂ) := e.value i p.1 p.2
  have analytic : AnalyticAt ℂ f (A,x₀) := by
    apply AnalyticAt.aeval_mvPolynomial
    rintro (_|j)
    · exact analyticAt_snd
    · exact analyticAt_pi_iff.mp (show AnalyticAt ℂ Prod.fst (A,x₀) from analyticAt_fst) j
  have der : HasDerivAt (fun z => f (A,z)) (aeval (snoc A x₀) (pderiv none (e.P i))) x₀ := by
    change HasDerivAt (fun z => aeval (snoc A z) (e.P i)) _ _
    simp only [← eval_atTuple, OAI.NumberTheory.Transcendence.Arith.atTuple_pderiv_none]
    exact Polynomial.hasDerivAt _ _
  obtain ⟨an, eq, zeros, -⟩ := OAI.Analysis.Nash.ClosestRoot.analytic_implicit_scalar (a := fun _ => x₀)
    analytic continuousAt_const (root A ha i) der ((h.good ha).ne_pderiv (root A ha i))
  refine an.congr ?_
  have ev := an.continuousAt.eventually ((Metric.isOpen_ball
    (x := x i) (ε := exp (-L))).mem_nhds (by rw [eq]; exact near A ha i))
  filter_upwards [nb, zeros, ev] with z hz sol close
  have hi {t} (ht : e.value i z t = 0) : OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Over z d t :=
    ⟨_, (h.fresh i).1.ne_zero, OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Fits.inc (h.size i).intMv h.range,
       (eval_atTuple ..).trans ht⟩
  exact OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Branch.coincide (h.shelf.gate hz)
    (by scl only [h.precision,h.shelf.loss,h.shelf.m1]) (hi sol) (hi (root z hz i))
    (Metric.mem_ball.mp close).le (near z hz i).le

variable [IsUltrametricDist F] [CompleteSpace F] [CharZero F] [IsAlgClosed F]

include h

lemma finite (t : ℤ) (tn : 0 < ‖(t : F)‖) (hs : ‖(t : F)‖ * (‖x‖+1) ≤ 1)
    (ht : ‖(t : F)‖⁻¹ ≤ q) :
    CoordsFinite x e K (exp (-L)) := by
  let a := x ∘ idx
  let R := TateAlgebra.T σ F (radius K)
  let b : σ → R := tcoord K a
  let j := algebraMap F R
  have mem : a ∈ omega (x ∘ idx) K := Metric.mem_ball_self (exp_pos _)
  have distB i : dist (b i) (j (a i)) ≤ exp (-K) := by
    change dist (j (a i) + TateAlgebra.T.X i) _ ≤ _
    rw [dist_eq_norm, add_sub_cancel_left, TateAlgebra.T.norm_X]
    exact le_rfl
  have discr : e.Good b := by
    apply unit_near (x := aeval a e.D)
    rw [map_int_aeval]
    have bb : 10 ≤ q^8 := by scl only [h.big]
    refine (wiggle bb (by scl only [h.vars,h.big]) (by scl only [h.plenty,h.large])
      ?_ distB h.discr_size).1.trans_lt ?_
    · intro i
      unfold j
      rw [norm_algebraMap']
      exact ((norm_le_pi_norm x _).trans h.norm).trans (by scl only [h.big])
    · apply lt_of_lt_of_le _ (h.discr mem)
      rw [exp_lt_exp]
      scl only [h.plenty,h.cash,h.big,h.loss]
  have each (i : ι) : ∃ y : R, e.value i b y = 0 ∧ dist y (j (x i)) ≤ exp (-L) := by
    obtain ⟨z,hz,dz⟩ := h.near mem i
    have low : exp (-L) ≤ ‖(t : F)‖ ^ ((e.P i).totalDegree + 1) := by
      scl only [h.big,h.loss,h.cash,(h.size i).1,tn,ht]
    have pay (r : ℝ) (hr : r ≤ ‖x‖+1) : ‖(t : F)‖ * r ≤ 1 :=
      (mul_le_mul_of_nonneg_left hr tn.le).trans hs
    have tone : ‖(t : F)‖ ≤ 1 := by simpa using pay 1 (le_add_of_nonneg_left (norm_nonneg _))
    have zn : ‖z‖ ≤ ‖x‖+1 := by
      rw [dist_eq_norm] at dz
      have diff := (norm_sub_norm_le ..).trans
        (dz.le.trans (exp_le_one_iff.mpr (by linarith only [h.large])))
      linarith only [diff,norm_le_pi_norm x i]
    have jet := (rotorBounds h.shelf (by linarith only [h.big]) h.size
      (by scl only [h.small,h.big]) (h.good mem) hz).2.1
    have cmp : exp (-L) ≤ exp (-B) := by scl only [h.precision,h.large]
    obtain ⟨y,hy,dy⟩ := hensel (e.P i) a b z t h.large h.plenty tone low
      (fun _ => pay _ ((norm_le_pi_norm x _).trans (le_add_of_nonneg_right zero_le_one)))
      (pay _ zn) hz (cmp.trans jet) distB
    refine ⟨y,hy,(dist_triangle_max ..).trans (max_le dy ?_)⟩
    rw [dist_eq_norm, ← map_sub, norm_algebraMap', ← dist_eq_norm]
    exact dz.le
  choose w root close using each
  exact ⟨w,⟨discr,root⟩,fun i => (dist_eq_norm ..).symm.trans_le (close i)⟩

end Ready

/-! ## Getting ready -/

lemma speed (s : Stage) {q δ : ℕ → ℝ} (hq : s.Little q) (qp : ∀ n, 0 < q n)
    (hδ : Tendsto δ atTop (𝓝 0)) {t : ℝ} (ht : t < 1) :
    ∀ᶠ n in atTop, 2*s.k n ^ t ≤ s.k n ^ (1-δ n) / (100*q n) := by
  obtain ⟨ε,hε,h⟩ := exists_between (show (0 : ℝ) < (1-t)/2 by linarith)
  filter_upwards [hq _ hε, hδ.eventually (ge_mem_nhds hε),
    s.mul_rpow (show t+ε < 1-ε by linarith) 200] with n hq' hδ' big
  rw [norm_of_nonneg (qp n).le] at hq'
  rw [le_div_iff₀ (by have := qp n; positivity)]
  rw [rpow_add (s.pos n)] at big
  calc
    _ = 200 * (s.k n ^ t * q n) := by ring
    _ ≤ 200 * (s.k n ^ t * s.k n ^ ε) := by have := s.pos n; gcongr
    _ ≤ _ := big.le.trans (rpow_le_rpow_of_exponent_le (s.one_lt n).le (by linarith))

-- Applying Ready on the whole tail of a seed. Dividing the
-- seed's precision by 100 q preserves Faint since q subpower.
lemma ready (U : ℝ) {s : Stage} {x : ι → F} {κ : ℝ}
    {e : ℕ → Equations idx} (h : Seed s x κ e) :
    ∃ L : ℕ → ℝ, s.Faint (fun n => exp (-(L n))) ∧ ∀ᶠ n in atTop,
      ∃ q D M d B, U ≤ q ∧ Ready x (e n) (s.k n) (L n) q D M d B := by
  obtain ⟨β,hb,hb'⟩ := exists_between (sub_lt_self 1 h.mem.1)
  obtain ⟨η,-,t,ht,ev⟩ := fits_shelf (x ∘ idx) h.mem hb 2
  obtain ⟨w,hw,sz⟩ := h.size
  obtain ⟨V,hv⟩ := (show ∀ᶠ V : ℝ in atTop,
      U ≤ V ∧ 10 ≤ V ∧ (Nat.card σ : ℝ) + 1 ≤ V ∧
      (Nat.card ι : ℝ) ≤ V ∧ ‖x‖ ≤ V by
        simp only [eventually_and]; exact
          ⟨eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _,
            eventually_ge_atTop _, eventually_ge_atTop _⟩).exists
  let q n := max (w n) V
  have hq : s.Little q := hw.max (s.little_const _)
  have qp n : 0 < q n := lt_of_lt_of_le (by norm_num) (hv.2.1.trans (le_max_right ..))
  let values n i := (e n).value i (x ∘ idx) (x i)
  have hf : s.Faint values := by
    intro u hu
    filter_upwards [eventually_all.mpr (fun i => h.close i u hu)] with n hn
    exact (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr hn
  obtain ⟨δ,hpos,tends,hval⟩ := faint_iff.mp hf
  let L n := s.k n ^ (1-δ n) / (100*q n)
  have eqn n : 100*q n * L n = s.k n ^ (1-δ n) :=
    mul_div_cancel₀ _ (by have := qp n; positivity)
  refine ⟨L, ?_, ?_⟩
  · intro u hu
    filter_upwards [speed s hq qp tends hu.2] with n hn
    rw [norm_of_nonneg (exp_pos _).le, exp_le_exp, neg_le_neg_iff]
    exact le_trans (le_mul_of_one_le_left (rpow_pos_of_pos (s.pos n) _).le one_le_two) hn
  filter_upwards [s.grows.eventually ev, hval, speed s hq qp tends hb',
    hq.pow 40 _ ht, hq.pow 40 _ (sub_pos.mpr h.mem.2)] with n shelf tiny fast small loss
  have v : V ≤ q n := le_max_right ..
  obtain ⟨u,b,g,j,p⟩ := hv
  refine ⟨q n,_,_,_,_,u.trans v,(sz n).weaken (le_max_left ..),
    h.fresh n, shelf (h.sep n), ?_, b.trans v, g.trans v, j.trans v, p.trans v,
    (le_abs_self _).trans small, ((le_abs_self _).trans loss).trans
      (le_mul_of_one_le_left (rpow_pos_of_pos (s.pos n) _).le one_le_two),
    fast, ?_⟩
  · intro i
    rw [eqn]
    exact (norm_le_pi_norm (values n) i).trans tiny
  · rw [eqn]
    exact rpow_le_self_of_one_le (s.one_lt n).le (sub_le_self _ (hpos n))

end Heights

public theorem CoordsArch.of_prerequisites : CoordsArch := by
  intro σ _ ι _ idx s x κ e h
  obtain ⟨L,hf,ev⟩ := Heights.ready 0 h
  refine ⟨_,hf,ev.mono fun n hn => ?_⟩
  obtain ⟨_,_,_,_,_,-,r⟩ := hn
  exact r.complex

public theorem CoordsPadic.of_prerequisites : CoordsPadic := by
  intro p _ σ _ ι _ idx s x κ e h
  obtain ⟨t,tn,hs⟩ := Heights.shrink_int p (‖x‖+1)
  obtain ⟨L,hf,ev⟩ := Heights.ready ‖(t : ℂ_[p])‖⁻¹ h
  refine ⟨_,hf,ev.mono fun n hn => ?_⟩
  obtain ⟨_,_,_,_,_,ht,r⟩ := hn
  exact r.finite t (norm_pos_iff.mpr (Int.cast_ne_zero.mpr tn)) hs ht

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

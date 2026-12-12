module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Interpolation
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.RationalRoot


@[expose] public section
noncomputable section

open Filter Polynomial

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert

/-- A generic sampler with no new integral elements. -/
structure Sample (R : Type) [CommRing R] where
  I : Type
  u : Ultrafilter I
  ev : I → R →+* ℚ
  inj {x : R} : (∀ᶠ i in (u : Filter I), ev i x = 0) → x = 0
  lift (P : R[X]) (hP : P.Monic) (f : I → ℚ) :
    (∀ᶠ i in (u : Filter I), (P.map (ev i)).eval (f i) = 0) →
    ∃ a : R, ∀ᶠ i in (u : Filter I), f i = ev i a

namespace Sample

variable {R S : Type} [CommRing R] [CommRing S]

abbrev filter (s : Sample R) := (s.u : Filter s.I)

lemma dense (s : Sample R) {x : R} (hx : x ≠ 0) :
    ∀ᶠ i in s.filter, s.ev i x ≠ 0 :=
  Ultrafilter.eventually_not.mpr fun h => hx (s.inj h)

lemma lift' (s : Sample R) (P : R[X]) (hP : P.Monic) (f : s.I → ℚ)
    (h : ∀ᶠ i in s.filter, (P.map (s.ev i)).eval (f i) = 0) :
    ∃ a : R, P.eval a = 0 ∧ ∀ᶠ i in s.filter, f i = s.ev i a := by
  obtain ⟨a,e⟩ := s.lift P hP f h
  refine ⟨a,s.inj ?_,e⟩
  filter_upwards [h,e] with i hi he
  rw [he, eval_map_apply] at hi
  exact hi

def transfer (e : R ≃+* S) (s : Sample S) : Sample R where
  I := s.I
  u := s.u
  ev i := (s.ev i).comp e
  inj {_} h := e.injective ((s.inj h).trans (map_zero e).symm)
  lift P hP f h := by
    simp_rw [← Polynomial.map_map] at h
    obtain ⟨a,ha⟩ := s.lift _ (hP.map _) f h
    exact ⟨e.symm a, by simpa using ha⟩

def trivial : Sample ℚ where
  I := Unit
  u := pure ()
  ev _ := .id ℚ
  inj := by simp
  lift _ _ f _ := ⟨f (), by simp⟩

/-! ## Extension to R[X] -/

private lemma bound (P : Polynomial R[X]) (hP : P.Monic) :
    ∃ d, ∀ (e : R →+* ℚ) (f : ℚ[X]),
      (P.map (mapRingHom e)).eval f = 0 → f.natDegree ≤ d := by
  refine ⟨P.support.sup fun i => (P.coeff i).natDegree, ?_⟩
  intro e f hf
  by_cases h : f = 0
  · simp [h]
  let p := P.map (mapRingHom e)
  have hne : p.trailingCoeff ≠ 0 :=
    mt trailingCoeff_eq_zero.mp (hP.map (mapRingHom e)).ne_zero
  have hd : f ∣ p.trailingCoeff := by
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot f from hf)
    rw [hq, trailingCoeff_mul, trailingCoeff_eq_coeff_zero (p := X - C f) (by simpa)]
    simp
  refine (natDegree_le_of_dvd hd hne).trans ?_
  let i := p.natTrailingDegree
  have E : p.trailingCoeff = (P.coeff i).map e := coeff_map (mapRingHom e) i
  rw [E] at hne ⊢
  have : i ∈ P.support := mem_support_iff.mpr (by intro h; simp [h] at hne)
  exact natDegree_map_le.trans (Finset.le_sup (f := fun i => (P.coeff i).natDegree) this)

variable [Algebra ℚ R]

private lemma lift_polynomial (s : Sample R)
    (P : Polynomial R[X]) (hP : P.Monic) (f : s.I → ℚ[X])
    (h : ∀ᶠ i in s.filter, (P.map (mapRingHom (s.ev i))).eval (f i) = 0) :
    ∃ p : R[X], ∀ᶠ i in s.filter, f i = p.map (s.ev i) := by
  -- specialize at fixed t
  have hex (t : ℕ) : ∃ a : R, ∀ᶠ i in s.filter, (f i).eval (t : ℚ) = s.ev i a := by
    refine s.lift (P.map (evalRingHom (t : R))) (hP.map _) (fun i => (f i).eval (t : ℚ)) ?_
    filter_upwards [h] with i hi
    have e : (s.ev i).comp (evalRingHom (t : R)) =
        (evalRingHom (t : ℚ)).comp (mapRingHom (s.ev i)) := by
      ext <;> simp
    rw [Polynomial.map_map, e, ← Polynomial.map_map]
    change eval (evalRingHom (t : ℚ) (f i)) _ = _
    rw [eval_map_apply, hi, map_zero]
  choose a ha using hex
  obtain ⟨d,hd⟩ := bound P hP
  -- interpolate at d+1 values
  let m := Finset.range (d+1)
  let g := Lagrange.basis m (Nat.cast : ℕ → ℚ)
  refine ⟨∑ t ∈ m, C (a t) * (g t).map (algebraMap ℚ R), ?_⟩
  filter_upwards [h, (eventually_all_finset m).mpr (fun t _ => ha t)] with i hi hi'
  have hdeg : (f i).degree < (m.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by simpa [m] using hd _ _ hi))
  refine (Lagrange.eq_interpolate (v := Nat.cast)
    Nat.cast_injective.injOn hdeg).trans ?_
  rw [Lagrange.interpolate_apply, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_map,
      RingHom.ext_rat ((s.ev i).comp (algebraMap ℚ R)) (RingHom.id ℚ),
      Polynomial.map_id, hi' t ht]

def poly (s : Sample R) (t : Sample ℚ[X]) : Sample R[X] where
  I := s.I × t.I
  u := s.u.bind fun i => t.u.map (Prod.mk i)
  ev ij := (t.ev ij.2).comp (mapRingHom (s.ev ij.1))
  inj {x} h := by
    change ∀ᶠ i in s.filter, ∀ᶠ j in t.filter,
      t.ev j (x.map (s.ev i)) = 0 at h
    ext n
    rw [coeff_zero]
    apply s.inj
    filter_upwards [h] with i hi
    rw [← coeff_map, t.inj hi, coeff_zero]
  lift P hP f h := by
    change ∀ᶠ i in s.filter, ∀ᶠ j in t.filter,
      (P.map ((t.ev j).comp (mapRingHom (s.ev i)))).eval (f (i,j)) = 0 at h
    let g i : ℚ[X] := Classical.epsilon fun q =>
      (P.map (mapRingHom (s.ev i))).eval q = 0 ∧ ∀ᶠ j in t.filter, f (i,j) = t.ev j q
    have h' : ∀ᶠ i in s.filter, (P.map (mapRingHom (s.ev i))).eval (g i) = 0 ∧
        ∀ᶠ j in t.filter, f (i,j) = t.ev j (g i) := by
      simp_rw [← Polynomial.map_map] at h
      filter_upwards [h] with i hi
      exact Classical.epsilon_spec (t.lift' _ (hP.map _) _ hi)
    obtain ⟨a,ha⟩ := s.lift_polynomial P hP g (h'.mono fun _ hi => hi.1)
    refine ⟨a,?_⟩
    change ∀ᶠ i in s.filter, ∀ᶠ j in t.filter, f (i,j) = t.ev j (a.map (s.ev i))
    filter_upwards [h',ha] with i hi e
    rw [← e]
    exact hi.2

def mvFin (s : Sample ℚ[X]) : (n : ℕ) → Sample (MvPolynomial (Fin n) ℚ)
  | 0 => transfer (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).toRingEquiv trivial
  | n+1 => transfer (MvPolynomial.finSuccEquiv ℚ n).toRingEquiv ((mvFin s n).poly s)

def mv (s : Sample ℚ[X]) (ι : Type) [Finite ι] : Sample (MvPolynomial ι ℚ) :=
  transfer (MvPolynomial.renameEquiv ℚ (Finite.equivFin ι)).toRingEquiv (s.mvFin _)

end Sample

/-! ## Univariate interpolation -/

namespace Univariate

open Topology Modularity.Switch.Interpolation
open scoped ContDiff

variable (P : Polynomial ℚ[X])

def realEval (x : ℝ) : ℚ[X] →+* ℝ :=
  eval₂RingHom (algebraMap ℚ ℝ) x

lemma realEval_rat (x : ℚ) (p : ℚ[X]) :
    realEval x p = p.eval x :=
  eval₂_at_apply ..

lemma analytic (x : ℝ) (p : ℚ[X]) :
    AnalyticAt ℝ (fun x => realEval x p) x := by
  simp_rw [realEval, coe_eval₂RingHom, eval₂_eq_eval_map]
  exact analytic_poly _

lemma result (hP : P.Monic) {K : Type} [Field K] [CharZero K] (e : ℚ[X] →+* K) :
    e (P.resultant P.derivative) = (P.map e).resultant (P.map e).derivative := by
  rw [← resultant_map_map, ← derivative_map, natDegree_derivative,
    natDegree_derivative, hP.natDegree_map]

lemma dense {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ᶠ a : ℚ in cofinite, p.eval a ≠ 0 := by
  simpa only [eventually_cofinite, not_not, IsRoot] using finite_setOfPred_isRoot hp

lemma separable (hP : P.Monic) (hp : Irreducible P) :
    ∀ᶠ a : ℚ in cofinite, (P.map (realEval a)).Separable := by
  have hd : P.resultant P.derivative ≠ 0 := by
    let K := FractionRing ℚ[X]
    have h : Irreducible (P.map (algebraMap _ K)) :=
      hP.irreducible_iff_irreducible_map_fraction_map.mp hp
    intro he
    have := result P hP (algebraMap _ K)
    rw [he, map_zero] at this
    exact (resultant_eq_zero_iff.mp this.symm).2 h.separable
  filter_upwards [dense hd] with a ha
  by_contra hn
  have := (resultant_eq_zero_iff (f := P.map (realEval a))).mpr
    ⟨.inl (hP.map _).ne_zero, hn⟩
  rw [← result P hP, realEval_rat, Rat.cast_eq_zero] at this
  exact ha this

lemma analytic_root (hP : P.Monic)
    {ι : Type} (u : Ultrafilter ι) (x : ι → ℝ) (a : ℝ)
    (hx : Tendsto x (u : Filter ι) (𝓝 a))
    (ha : (P.map (realEval a)).Separable)
    (y : ι → ℝ) (hy : ∀ᶠ i in (u : Filter ι), (P.map (realEval (x i))).eval (y i) = 0) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f a ∧ ∀ᶠ i in (u : Filter ι), y i = f (x i) := by
  let cb z := cauchyBound (P.map (realEval z))
  have hc : ContinuousAt cb a := by
    unfold cb cauchyBound
    simp_rw [hP.natDegree_map, (hP.map _).leadingCoeff, nnnorm_one, div_one, coeff_map]
    refine ContinuousAt.add ?_ continuousAt_const
    exact ContinuousAt.finset_sup_apply fun _ _ => (analytic ..).continuousAt.nnnorm
  obtain ⟨r,hr⟩ := exists_gt (cb a)
  obtain ⟨b,hb⟩ : ∃ b, Tendsto y (u : Filter ι) (𝓝 b) := by
    have bound : ∀ᶠ i in (u : Filter ι), y i ∈ Metric.closedBall 0 r := by
      filter_upwards [hy,(hc.tendsto.comp hx).eventually (gt_mem_nhds hr)] with i hi h
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (IsRoot.norm_lt_cauchyBound (hP.map _).ne_zero hi).le.trans h.le
    obtain ⟨b,_,hb⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds
      (u.map y) (le_principal_iff.mpr bound)
    exact ⟨b,hb⟩
  let F (p : ℝ × ℝ) := (P.map (realEval p.1)).eval p.2
  have hF : AnalyticAt ℝ F (a,b) := by
    unfold F
    simp_rw [eval_eq_sum_range, hP.natDegree_map, coeff_map]
    exact Finset.analyticAt_fun_sum _ fun _ _ =>
      ((analytic ..).comp analyticAt_fst).mul (analyticAt_snd.pow _)
  have hab : F (a,b) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      (hF.continuousAt.tendsto.comp (hx.prodMk_nhds hb)) tendsto_const_nhds hy
  let z := (P.map (realEval a)).derivative.eval b
  have hz : z ≠ 0 := by
    unfold F at hab
    simpa [z] using ha.aeval_derivative_ne_zero (x := b) (by simpa)
  -- implicit-function snippet adapted from Geo/An/Henselian
  have hd : HasDerivAt (fun y => F (a,y)) z b := (P.map (realEval a)).hasDerivAt b
  have hinv : (fderiv ℝ F (a,b) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    rw [((hF.differentiableAt.hasFDerivAt.comp b
      (hasFDerivAt_prodMk_right a b)).unique hd.hasFDerivAt)]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 z hz), rfl⟩
  have hc := hF.contDiffAt (n := ω)
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨_, (hc.contDiffAt_implicitFunction pn hinv).analyticAt, ?_⟩
  filter_upwards [(hx.prodMk_nhds hb).eventually
      (hc.eventually_apply_eq_iff_implicitFunction pn hinv), hy] with i hi hyi
  exact (hi.mp (hyi.trans hab.symm)).symm

lemma common_den (a : ℚ) (s : Finset ℚ[X]) :
    ∃ D : ℕ, D ≠ 0 ∧ ∃ k : ℕ, ∀ (i : ℤ) (n : ℕ), n ≠ 0 → ∀ p ∈ s,
      D * (n : ℚ)^k * p.eval (a + i/n) ∈ whole ℚ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1,one_ne_zero,0,by simp⟩
  | insert p s _ ih =>
    obtain ⟨D,d,k,hk⟩ := denominators a p
    obtain ⟨E,e,l,hl⟩ := ih
    refine ⟨D*E,mul_ne_zero d e,k+l,fun i n hn q hq => ?_⟩
    rw [Nat.cast_mul, pow_add, mul_mul_mul_comm]
    rcases Finset.mem_insert.mp hq with rfl|hq
    · rw [mul_comm (D * (n : ℚ)^k), mul_assoc]
      exact mul_mem (mul_mem (natCast_mem _ _) (pow_mem (natCast_mem _ _) _)) (hk i n hn)
    · rw [mul_assoc]
      exact mul_mem (mul_mem (natCast_mem _ _) (pow_mem (natCast_mem _ _) _)) (hl i n hn q hq)

lemma denominator_root (hP : P.Monic) (a : ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∃ k : ℕ, ∀ (i : ℤ) (n : ℕ), n ≠ 0 → ∀ y : ℚ,
      (P.map (evalRingHom (a + i/n))).eval y = 0 →
      D * (n : ℝ)^k * y ∈ whole ℝ := by
  classical
  obtain ⟨D,d,k,h⟩ := common_den a (P.support.image P.coeff)
  refine ⟨D,d,k,fun i n hn y hy => ?_⟩
  let c := D * (n : ℚ)^k
  obtain ⟨q,hq⟩ : ∃ q : ℤ[X], q.map (algebraMap ℤ ℚ) =
      C c * P.map (evalRingHom (a + i/n)) := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    intro j
    rw [coeff_C_mul, coeff_map]
    by_cases h0 : P.coeff j = 0
    · exact ⟨0, by simp [h0]⟩
    exact h i n hn _ (Finset.mem_image_of_mem _ (mem_support_iff.mpr h0))
  have hz : aeval y q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hq, eval_mul, hy, mul_zero]
  obtain ⟨z,e⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_leadingCoeff_smul q y hz)
  rw [Algebra.smul_def, ← leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
      hq, leadingCoeff_mul, leadingCoeff_C, (hP.map _).leadingCoeff, mul_one] at e
  refine ⟨z, ?_⟩
  simpa [c] using congrArg (fun x : ℚ => (x : ℝ)) e

lemma project (p : ℝ[X]) :
    ∃ q : ℚ[X], ∀ x y : ℚ, p.eval (x : ℝ) = y → q.eval x = y := by
  obtain ⟨l,e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective)
  have eq (p : ℝ[X]) : ∃ q : ℚ[X], ∀ x : ℚ, q.eval x = l (p.eval (x : ℝ)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hq
      exact ⟨a+b, by simp [ha,hb]⟩
    | monomial n c =>
      refine ⟨monomial n (l c), fun x => ?_⟩
      rw [eval_monomial, eval_monomial, mul_comm c, ← Rat.cast_pow,
          ← smul_eq_mul (α := ℝ), Rat.cast_smul_eq_qsmul, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨q,hq⟩ := eq p
  exact ⟨q, fun x y h => by rw [hq,h]; exact DFunLike.congr_fun e y⟩

def v : Ultrafilter (ℤ × ℕ) :=
  (Ultrafilter.of cofinite).bind fun i => U.map (Prod.mk i)

def point (a : ℚ) (z : ℤ × ℕ) : ℚ := a + z.1 / z.2

lemma tends (a : ℚ) : Tendsto (point a) (v : Filter _) (𝓝[≠] a) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  change ∀ᶠ i : ℤ in (Ultrafilter.of (cofinite : Filter ℤ) : Filter _), ∀ᶠ n : ℕ in (U : Filter _),
    a + i/n ∈ s
  have : ∀ᶠ i : ℤ in cofinite, i ≠ 0 := by rw [eventually_cofinite]; simp
  refine (this.filter_mono (Ultrafilter.of_le _)).mono fun i hi => ?_
  suffices h : Tendsto (fun n : ℕ => a + i/n) (U : Filter _) (𝓝[≠] a) from h hs
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa [U] using (tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := (i : ℚ))).div_atTop
        (tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)))
  · filter_upwards [(eventually_gt_atTop (0 : ℕ)).filter_mono (Ultrafilter.of_le _)] with n hn
    simp [hi,hn.ne']

lemma interpolate_at (hP : P.Monic) (a : ℚ)
    (ha : (P.map (realEval a)).Separable)
    (y : ℤ × ℕ → ℚ) (hy : ∀ᶠ z in (v : Filter _),
      (P.map (evalRingHom (point a z))).eval (y z) = 0) :
    ∃ p : ℚ[X], P.eval p = 0 := by
  have ht : Tendsto (fun z => (point a z : ℝ)) (v : Filter _) (𝓝 (a : ℝ)) :=
    (Rat.continuous_coe_real.tendsto _).comp ((tends a).mono_right nhdsWithin_le_nhds)
  obtain ⟨f,hf,e⟩ := analytic_root P hP v _ _ ht ha (fun z => (y z : ℝ)) (by
    filter_upwards [hy] with z hz
    have h : realEval (point a z) = (algebraMap ℚ ℝ).comp (evalRingHom (point a z)) :=
      RingHom.ext (realEval_rat _)
    rw [h, ← Polynomial.map_map, show (y z : ℝ) = algebraMap ℚ ℝ (y z) by rfl,
        eval_map_apply, hz, map_zero])
  have nw : ¬ Wild a f := by
    intro hw
    obtain ⟨D,hD,k,hk⟩ := denominator_root P hP a
    have avoid := hw.avoid U _ (tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _))
      (show (D : ℝ) ≠ 0 by exact_mod_cast hD) k
    have avoid' : ∀ᶠ z : ℤ × ℕ in (v : Filter _),
        0 < z.2 ∧ (D : ℝ) * (z.2 : ℝ) ^ k * f ((a : ℝ) + z.1 / z.2) ∉ whole ℝ := by
      have pos : ∀ᶠ n in (U : Filter ℕ), 0 < n :=
        Ultrafilter.of_le _ (eventually_gt_atTop 0)
      exact (avoid.filter_mono (Ultrafilter.of_le _)).mono fun _ hi => pos.and hi
    obtain ⟨z,⟨hz,ey⟩,hn,hnot⟩ := ((hy.and e).and avoid').exists
    apply hnot
    unfold point at ey
    push_cast at ey
    rw [← ey]
    exact hk _ _ hn.ne' _ hz
  unfold Wild at nw
  push Not at nw
  obtain ⟨q,hq⟩ := nw hf
  obtain ⟨p,hp⟩ := project q
  have he : ∀ᶠ z in (v : Filter _), y z = p.eval (point a z) := by
    filter_upwards [ht.eventually hq,e] with z hz ey using (hp _ _ (ey.trans hz).symm).symm
  refine ⟨p,?_⟩
  by_contra hn
  obtain ⟨z,⟨hz,hz'⟩,hn⟩ := ((hy.and he).and
    (show ∀ᶠ z in (v : Filter _), (P.eval p).eval (point a z) ≠ 0 from
      ((tends a).mono_right (nhdsNE_le_cofinite _)).eventually (dense hn))).exists
  rw [hz', ← coe_evalRingHom (point a z), eval_map_apply] at hz
  exact hn hz

abbrev Index := ℚ × ℤ × ℕ

def u : Ultrafilter Index :=
  (Ultrafilter.of cofinite).bind fun a => v.map (Prod.mk a)

def evalQ (z : Index) : ℚ[X] →+* ℚ :=
  evalRingHom (point z.1 z.2)

lemma interpolate (hP : P.Monic) (y : Index → ℚ)
    (hy : ∀ᶠ z in (u : Filter _), (P.map (evalQ z)).eval (y z) = 0) :
    ∃ p, ∀ᶠ z in (u : Filter _), y z = evalQ z p := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with | _ n ih =>
  by_cases hp : Irreducible P
  · obtain ⟨p,e⟩ : ∃ p, P.eval p = 0 := by
      have h := (separable P hP hp).filter_mono (Ultrafilter.of_le _)
      change ∀ᶠ a : ℚ in (Ultrafilter.of (cofinite : Filter ℚ) : Filter _),
        ∀ᶠ z in (v : Filter _),
          (P.map (evalQ (a,z))).eval (y (a,z)) = 0 at hy
      obtain ⟨a,ha,hya⟩ := (h.and hy).exists
      exact interpolate_at P hP a ha _ hya
    have d := (irreducible_X_sub_C p).dvd_symm hp (dvd_iff_isRoot.mpr e)
    refine ⟨p,hy.mono fun z hz => ?_⟩
    have : ((X - C p).map (evalQ z)).eval (y z) = 0 :=
      IsRoot.dvd hz (_root_.map_dvd (mapRingHom (evalQ z)) d)
    simpa [sub_eq_zero] using this
  · have h1 : P ≠ 1 := by
      intro e
      obtain ⟨z,hz⟩ := hy.exists
      simp [e] at hz
    rw [hP.irreducible_iff_natDegree', and_iff_right h1] at hp
    push Not at hp
    obtain ⟨f,g,hf,hg,rfl,hlt⟩ := hp
    rw [hn, Finset.mem_Ioc] at hlt
    rw [natDegree_mul hf.ne_zero hg.ne_zero] at hn
    simp_rw [Polynomial.map_mul, eval_mul, mul_eq_zero] at hy
    rcases Ultrafilter.eventually_or.mp hy with h|h
    · exact ih _ (by omega) _ hf h rfl
    · exact ih _ (by omega) _ hg h rfl

def sample : Sample ℚ[X] where
  I := Index
  u := u
  ev := evalQ
  lift := interpolate
  inj {x} h := by
    by_contra hn
    change ∀ᶠ a : ℚ in (Ultrafilter.of (cofinite : Filter ℚ) : Filter _),
      ∀ᶠ z in (v : Filter _), x.eval (point a z) = 0 at h
    obtain ⟨a,ha⟩ := h.exists
    obtain ⟨z,e,n⟩ := (ha.and
      (((tends a).mono_right (nhdsNE_le_cofinite _)).eventually (dense hn))).exists
    exact n e

end Univariate

def sample (ι : Type) [Finite ι] : Sample (MvPolynomial ι ℚ) :=
  Univariate.sample.mv ι

end OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert

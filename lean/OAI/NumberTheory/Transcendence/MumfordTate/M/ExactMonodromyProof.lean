module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactMonodromy
public import OAI.NumberTheory.Transcendence.Exponential.Headline
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactConn
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots


@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH


lemma exp_finite (hai : Exponential.LogAI.{0}) {z : ℂ} (hz : z ∈ qbar)
    (he : Complex.exp (z * tatePeriod) ∈ qbar) :
    IsOfFinOrder (Complex.exp (z * tatePeriod)) := by
  obtain ⟨q,hq⟩ : ∃ q : ℚ, q • tatePeriod = z * tatePeriod := by
    by_contra! h
    have t := hai _ _ (by
      intro i
      fin_cases i
      · simp
      · exact he)
      ((LinearIndependent.pair_iff' tatePeriod_ne_zero).mpr h)
    exact (LinearIndependent.pair_iff' tatePeriod_ne_zero).mp t.linearIndependent ⟨z,hz⟩ rfl
  rw [Rat.smul_def] at hq
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q.den, q.den_pos, ?_⟩
  rw [← Complex.exp_nat_mul, ← hq, ← mul_assoc,
    show (q.den : ℂ) * q = q.num by exact_mod_cast q.den_mul_eq_num,
    Complex.exp_int_mul, exp_tatePeriod, one_zpow]

lemma factorial_dvd_of_totient {m d : ℕ} (hm : 0 < m) (h : m.totient ≤ d) :
    m ∣ (2 * d).factorial := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  rintro p (_|k) hp hd
  · simp
  have t := (Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd hd)).trans h
  rw [Nat.totient_prime_pow_succ hp] at t
  refine Nat.dvd_factorial (pow_pos hp.pos _) (le_trans ?_ (Nat.mul_le_mul_left 2 t))
  rw [pow_succ, mul_left_comm]
  have := hp.two_le
  exact Nat.mul_le_mul_left _ (by omega)

variable {B : L.Base} {n : Type} [Fintype n] [DecidableEq n]
  {R : Matrix n n ℂ} {M : Matrix n n ℤ}

lemma Wind.clears (h : Wind R M 1) (hai : Exponential.LogAI.{0})
    (halg : ∀ z ∈ spectrum ℂ R, z ∈ qbar) :
    Clears R (2 * Fintype.card n).factorial := by
  intro z hz
  let w := Complex.exp (-z * tatePeriod)
  have hw : w ∈ spectrum ℂ (M.map (algebraMap ℤ ℂ)) := by
    rw [h.spectra]
    exact ⟨z,hz, by simp [w, mul_comm]⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
    Polynomial.IsRoot, eval_map_algebraMap] at hw
  have hi : IsIntegral ℤ w := ⟨_, M.charpoly_monic, hw⟩
  have hp : 0 < orderOf w := orderOf_pos_iff.mpr (exp_finite hai
    (qbar.neg_mem (halg z hz)) (mem_algebraicClosure_iff.mpr hi.tower_top.isAlgebraic))
  have d := natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hi hw)
    M.charpoly_monic.ne_zero
  rw [← cyclotomic_eq_minpoly (IsPrimitiveRoot.orderOf w) hp, natDegree_cyclotomic,
    Matrix.charpoly_natDegree_eq_dim] at d
  have e := orderOf_dvd_iff_pow_eq_one.mp (factorial_dvd_of_totient hp d)
  unfold w at e
  rw [← Complex.exp_nat_mul, ← mul_assoc, mul_neg, Complex.exp_eq_one_iff] at e
  obtain ⟨a,ha⟩ := e
  refine ⟨-a, ?_⟩
  rw [Int.cast_neg]
  exact neg_eq_iff_eq_neg.mp (mul_right_cancel₀ tatePeriod_ne_zero ha)

lemma spectrum_algebraic (hR : ∀ i j, R i j ∈ qbar) :
    ∀ z ∈ spectrum ℂ R, z ∈ qbar := by
  intro z hz
  let R' : Matrix n n qbar := of fun i j => ⟨_,hR i j⟩
  change z ∈ spectrum ℂ (R'.map (algebraMap qbar ℂ)) at hz
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, IsRoot,
    eval_map_algebraMap] at hz
  exact mem_algebraicClosure_iff.mpr (isIntegral_trans z
    (show IsIntegral qbar z from ⟨_, R'.charpoly_monic, hz⟩)).isAlgebraic

structure AlgebraicChart (N : Potential B n) (coord : B.plane → ℂ) (R : Matrix n n ℂ) :
    Prop where
  logChart : LogChart N coord R
  algebraic : ∀ z ∈ spectrum ℂ R, z ∈ qbar

lemma finite_chart (N : Matrix n n ℚ[X]) {a : ℂ} (ha : a ∈ B.poles) :
    AlgebraicChart (finiteConn B N) (fun x => (x : ℂ) - a)
      (conn (derivative B.line.d) N a) := by
  have hp := (pole_iff _).mp ha
  have hqa : a ∈ qbar := mem_algebraicClosure_iff.mpr ⟨_,B.line.ne,hp⟩
  have hq (p : ℚ[X]) : evQ a p ∈ qbar := by
    change aeval (qbar.val ⟨a,hqa⟩) p ∈ qbar
    rw [aeval_algHom_apply]
    exact (aeval (⟨a,hqa⟩ : qbar) p).prop
  refine ⟨?_, spectrum_algebraic fun _ _ =>
    qbar.mul_mem (qbar.inv_mem (hq _)) (hq _)⟩
  have hl : Tendsto (· + a) (𝓝[≠] (0 : ℂ)) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using tendsto_nhdsWithin_of_tendsto_nhds
        ((continuousAt_id (x := (0 : ℂ))).add_const a)
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using hx
  refine ⟨by fun_prop, fun x => sub_ne_zero.mpr
    (ne_of_mem_of_not_mem ha (show (x : ℂ) ∉ B.poles from x.prop)).symm,
    (· + a), _, fun x => sub_add_cancel .., (tendsto_conn B.sep hp N).comp hl, ?_⟩
  filter_upwards [hl.eventually ((cofinite_plane B).filter_mono (nhdsNE_le_cofinite _))]
    with t ht
  refine ⟨ht,1,(hasDerivAt_id' _).add_const _, fun r e => ?_⟩
  simp [finiteConn, Route.conn, e]

lemma cusp_chart (N : Matrix n n ℚ[X]) :
    AlgebraicChart (finiteConn B N) (fun x => (x : ℂ) - 0) (complexRes N) := by
  have eq : conn (derivative B.line.d) N 0 = complexRes N := by
    apply conn_zero
    simp [B.d_eq_tail, B.tailPoly_zero]
  exact eq ▸ finite_chart N B.zero_mem

lemma infinity_chart (N : Matrix n n ℚ[X]) {q : ℚ[X]} (hq : q.eval 0 = 1) :
    AlgebraicChart (reciprocal B q N) (fun x => (x : ℂ)⁻¹) (complexRes N) := by
  refine ⟨?_, spectrum_algebraic fun _ _ => qbar.algebraMap_mem _⟩
  refine ⟨continuous_subtype_val.inv₀ B.ne_zero, fun x => inv_ne_zero (B.ne_zero _),
    (·⁻¹), conn q N, fun x => inv_inv _, ?_, ?_⟩
  · have hc (p : ℚ[X]) : ContinuousAt (fun t => evQ t p) 0 :=
      (p.hasDerivAt_aeval _).continuousAt
    have h : ContinuousAt (conn q N) 0 :=
      ((hc q).inv₀ (by simp [evQ_zero, hq])).smul
        (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hc (N i j))
    rw [complexRes, ← conn_zero hq]
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    (inv_injective.tendsto_cofinite.eventually (cofinite_plane B)).filter_mono
      (nhdsNE_le_cofinite _)] with t ht ht'
  change t ≠ 0 at ht
  refine ⟨ht', _, (hasDerivAt_id' t).inv ht, fun r e => ?_⟩
  rw [reciprocal_eq, e, inv_inv, smul_smul, show t * (-1 / t^2) * -t = 1 by
    field_simp, one_smul]

variable {N : Potential B n} {J : Journey B n} {coord : B.plane → ℂ}

lemma AlgebraicChart.clears (h : AlgebraicChart N coord R)
    (ht : J.Travels) (hr : J.Runs N) (hai : Exponential.LogAI.{0}) :
    Clears R (2 * Fintype.card n).factorial :=
  (h.logChart.wind ht hr).1.elim fun _ hw => hw.clears hai h.algebraic

lemma LogChart.unip (h : LogChart N coord R)
    (ht : J.Travels) (hr : J.Runs N) {e : ℕ} (hc : Clears R e)
    {D : ℝ → Set ℂ} (hd : ∀ d (x : B.plane), (x : ℂ) ∈ D d → ‖coord x‖ < d) :
    ∃ d > 0, J.LocalPower (D d) e := by
  obtain ⟨d,hpos,w⟩ := (h.wind ht hr).2
  refine ⟨d,hpos,fun r p hp => ?_⟩
  obtain ⟨_,hw⟩ := w r p (fun t => hd _ _ (hp t))
  exact hw.nil hc

lemma AlgebraicChart.quasi (h : AlgebraicChart N coord R)
    (ht : J.Travels) (hr : J.Runs N) (hai : Exponential.LogAI.{0})
    {D : ℝ → Set ℂ} (hd : ∀ d (x : B.plane), (x : ℂ) ∈ D d → ‖coord x‖ < d) :
    ∃ d > 0, ∃ e > 0, J.LocalPower (D d) e := by
  obtain ⟨d,hpos,u⟩ := h.logChart.unip ht hr (h.clears ht hr hai) hd
  exact ⟨d,hpos,_,Nat.factorial_pos _,u⟩

theorem Monodromy.assemblyStep (hai : Exponential.LogAI.{0}) : Monodromy where
  clears ht hr := (cusp_chart _).clears ht hr hai
  good ht hr h hn := by
    refine ⟨ht.loopRep, ht, hr, hr.charts, h, hn, ⟨fun a ha =>
      (finite_chart _ ha).quasi ht hr hai (by simp [Metric.mem_ball, dist_eq_norm]), ?_⟩, ?_⟩
    · obtain ⟨q,hq,N,T,hT⟩ := h
      exact (infinity_chart N hq.zero).quasi (ht.gauge T) (hr.gauge hT) hai
        (D := fun d => {z | ‖z⁻¹‖ < d}) (fun _ _ => id)
    exact (cusp_chart _).logChart.unip ht hr
      (Clears.nil (hn.map (algebraMap ℚ ℂ).mapMatrix)) (by simp)

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

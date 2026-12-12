module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Bounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.PolynomialRescaling
import OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Slice
import all OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.TwoBoxBounds

-- Need internal lemma 'visible' for substantial reuse (elimination).

/-!
# Uniform polydisk bound

Applications of high-index extraction at both places.
Given center separation with exponent κ, take
r = K^ξ where ξ (depending on κ and dimension) is
small enough for extraction cost with parameter
D = r^5 to stay below K^κ, with room.
Then for K large, d ≥ 1, a nonzero integer polynomial
of degree ≤ d and log coefficient norm ≤ dr
cannot be tiny (values ≤ exp(-dK/r)) throughout
even the small ball of radius exp(-2K).

* Archimedean: Tiny implies ExtractIn, which via extract
  leads to violation of center separation.
* Nonarchimedean: center separation implies Visible;
  already prevents tiny values everywhere.
  This needs a scaling into the unit ball.

Based on and using modified code from
`OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Finish`,
`OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.Window`. Other tiny snippets e.g.
norm of p as in Arith.Local.Basic.

This builds on the proof of the return bounds.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Real Filter MvPolynomial OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc

namespace Heights

variable {σ : Type} [Fintype σ] {r K κ ξ : ℝ}

lemma choose_exp (n : ℕ) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ c : ℝ, ∀ᶠ K in atTop,
      let r := K ^ ξ
      let B := extCost (r^5) n
      1 ≤ K ∧
      100 ≤ r ∧ (n : ℝ) ≤ r ∧ c ≤ r ∧
      1 ≤ B ∧ B*r^2 ≤ K^κ := by
  obtain ⟨p,q⟩ := hκ
  let E : ℝ := 5 * (1000:ℝ)^(n+1) + 2
  have hE : 1 ≤ E := (by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_left (by positivity))
  have pos : 0 < κ/E := by positivity
  refine ⟨κ/E, ⟨pos, (div_le_self p.le hE).trans_lt q⟩, fun c => ?_⟩
  have large : ∀ᶠ K : ℝ in atTop, 100 ≤ K^(κ/E) ∧ (n : ℝ) ≤ K^(κ/E) ∧ c ≤ K^(κ/E) := by
    scl only [pos]
  filter_upwards [eventually_ge_atTop 1, large] with K k ⟨h,h',hc⟩
  have pk : 0 < K := by positivity
  refine ⟨k,h,h',hc, one_le_rpow (one_le_pow₀ (by linarith)) (by positivity), ?_⟩
  apply le_of_eq
  rw [extCost, ← rpow_natCast_mul, ← rpow_natCast _ 2, ← rpow_add, ← rpow_mul]
  · norm_num; rw [show _ + 2 = E from rfl, div_mul_cancel₀ κ (by positivity)]
  all_goals positivity

lemma unit_small {P : MvPolynomial σ ℤ} {d : ℕ}
    (hr : 100 ≤ r) (n : (Nat.card σ : ℝ) ≤ r)
    (hd : P.totalDegree ≤ d) (h : CoeffBound (d*r*2) P) :
    OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Small ic P (d*r^2) := by
  refine (small_of_coeff (a := d*r*4) (fun m => ?_)).mono (by scl only [hr,n,hd])
  rw [ic, Int.coe_castRingHom, Complex.norm_intCast, ← Int.norm_eq_abs]
  exact (h m).trans (by scl only [hr])

lemma arch_run {B T : ℝ} {a : σ → ℂ}
    (hr : 100 ≤ r) (n : (Nat.card σ : ℝ) ≤ r)
    (ha : ‖a‖ ≤ r)
    (hb : B = extCost (r^5) (Nat.card σ)) (bp : 1 ≤ B) (cost : B*r^2 ≤ T)
    (tk : T ≤ K)
    (sep : ∀ Q, Q ≠ 0 → SizeBound T Q → exp (-(K/T)) < ‖aeval a Q‖)
    {d : ℕ} (d1 : 1 ≤ d) (P : MvPolynomial σ ℤ) (hp : P ≠ 0)
    (deg : P.totalDegree ≤ d) (h : CoeffBound (d*r) P) :
    ∃ z ∈ omega a (2*K), exp (-(d*(K/r))) < ‖aeval z P‖ := by
  have kp : 1 ≤ K := by scl only [bp,cost,hr,tk]
  by_contra! tiny
  have input : ExtractIn (r^5) 1 (8*K) d a P := by
    refine ⟨hp, by scl only [deg,hr], ?_, fun z hz => ?_⟩
    · exact (unit_small hr n deg fun m =>
        (h m).trans (by scl only [hr])).mono (by scl only [hr])
    · have dist : dist z a ≤ bit(-(8*K)) :=
        (dist_pi_le_iff (bit_pos _).le).mpr fun i => by rw [dist_eq_norm]; exact hz i
      exact (tiny z (Metric.mem_ball.mpr (dist.trans_lt (by scl only [kp])))).trans
        (by scl only [kp,d1,hr])
  have short : Short (8*K/B) a :=
    fun i => ((norm_le_pi_norm a i).trans ha).trans (by scl only [bp,cost,hr,tk])
  obtain ⟨Q,e⟩ := extract (by scl only [hr]) le_rfl (by scl only [hr,n]) le_rfl
    (by exact_mod_cast d1) (by rw [← hb]; scl only [bp,cost,hr,tk]) (hb ▸ short) input
  rw [← hb] at e
  have ne : Q ≠ 0 := fun z ↦ e.pos.ne' (by rw [z, totalDegree_zero])
  have size : SizeBound T Q := by
    refine ⟨e.degree.trans (by scl only [bp,cost,hr]), fun j => ?_⟩
    have c := e.unit.coeff j
    rw [ic, Int.coe_castRingHom, Complex.norm_intCast, ← Int.norm_eq_abs] at c
    exact c.trans (by scl only [bp,cost,hr,e.degree])
  exact (sep Q ne size).not_ge (e.center.trans (by scl only [bp,cost,hr,kp]))

lemma balls_arch : BallsAt ℂ := by
  intro σ _ a κ hκ
  obtain ⟨ξ, hx, ev⟩ := choose_exp (Nat.card σ) hκ
  refine ⟨ξ, hx, ?_⟩
  filter_upwards [ev ‖a‖] with K ⟨kp,hr,n,ha,bp,cost⟩ sep d d1 P hp deg h
  have k : 0 < K := by positivity
  rw [rpow_sub k, rpow_one]
  exact arch_run hr n ha rfl bp cost (rpow_le_self_of_one_le kp hκ.2.le)
    (fun Q ne sz => by simpa [rpow_sub k] using sep Q ne sz) d1 P hp deg h

open OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation

variable {p : ℕ} [Fact p.Prime]

public theorem shrink_int (p : ℕ) [Fact p.Prime] (M : ℝ) :
    ∃ t : ℤ, t ≠ 0 ∧ ‖(t : ℂ_[p])‖ * M ≤ 1 := by
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const M
    |>.eventually_le_const (show 0 * M < 1 by simp)).exists
  exact ⟨(p:ℤ)^n, pow_ne_zero _ (by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero),
    by simpa using hn⟩

lemma padic_run {B T : ℝ} {a : σ → ℂ_[p]}
    (hr : 100 ≤ r) (n : (Nat.card σ : ℝ) ≤ r)
    {t : ℤ} (tn : t ≠ 0)
    (ha : ‖(t : ℂ_[p])‖ * ‖a‖ ≤ 1)
    (ht : ‖t‖ ≤ r) (it : ‖(t : ℂ_[p])‖⁻¹ ≤ r)
    (hb : extCost (r^5) (Nat.card σ) ≤ B) (bp : 1 ≤ B) (cost : B*r^2 ≤ T)
    (tk : T ≤ K)
    (sep : ∀ Q, Q ≠ 0 → SizeBound T Q → exp (-(K/T)) < ‖aeval a Q‖)
    {d : ℕ} (d1 : 1 ≤ d) (P : MvPolynomial σ ℤ) (hp : P ≠ 0)
    (deg : P.totalDegree ≤ d) (h : CoeffBound (d*r) P) :
    ∃ z ∈ omega a (2*K), exp (-(d*(K/r))) < ‖aeval z P‖ := by
  have gap : Gap (fun i => (t : ℂ_[p]) * a i) B (K/T) := by
    intro Q ne hQ
    have up := puff_coeff (P := Q) (B := B) hQ.2 t id fun _ h => h
    rw [← eq_intCast (algebraMap ℤ ℂ_[p]) t, ← aeval_puff tn Q a]
    refine (sep _ (puff_ne tn ne _) ⟨?_, fun m => (up m).trans ?_⟩).le
    · rw [puff_degree tn]
      exact hQ.1.trans (by scl only [bp,cost,hr])
    · rw [puff_degree tn, exp_le_exp]
      scl only [bp,cost,hr,hQ.1,ht,norm_nonneg t]
  have vis : Window.HasTwoBoxLowerBounds (fun i => (t : ℂ_[p]) * a i) (8*K) (r^5) :=
    Window.visible gap (fun i => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) (norm_nonneg _)).trans ha)
      le_rfl (by scl only [n,hr]) (by scl only [hr]) hb
      (by scl only [bp,cost,hr,tk]) (by scl only [bp,cost,hr,tk])
  have deg' : (down t P).totalDegree ≤ d := by rw [puff_degree tn]; exact deg
  obtain ⟨x,hx,v⟩ := vis (P := down t P) (puff_ne tn hp _) (unit_small hr n deg'
    (fun m => (puff_coeff h t _ (fun _ _ => Nat.sub_le ..) m).trans (by
      rw [exp_le_exp]
      calc
        _ ≤ d*r + d*r := by gcongr
        _ = _ := by ring)))
  have ts : (t : ℂ_[p]) ≠ 0 := Int.cast_ne_zero.mpr tn
  let z i := x i / t
  have tz : (fun i => (t : ℂ_[p]) * z i) = x :=
    funext fun i => mul_div_cancel₀ _ ts
  have rk : r ≤ K := by scl only [bp,cost,hr,tk]
  refine ⟨z, Metric.mem_ball.mpr ((dist_pi_lt_iff (exp_pos _)).mpr fun i => ?_), ?_⟩
  · dsimp only [z]
    rw [dist_eq_norm, div_sub' ts, norm_div]
    have tp := norm_pos_iff.mpr ts
    exact (div_le_div_of_nonneg_right (hx i).le tp.le).trans_lt (by scl only [hr,rk,it,tp])
  · rw [← tz, ← eq_intCast (algebraMap ℤ ℂ_[p]) t, aeval_down tn, eq_intCast,
      norm_mul, norm_pow] at v
    exact lt_of_lt_of_le (by scl only [d1,deg',hr,n,rk]) (v.trans
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (IsUltrametricDist.norm_intCast_le_one _ _))))

lemma balls_padic : BallsAt ℂ_[p] := by
  intro σ _ a κ hκ
  obtain ⟨ξ, hx, ev⟩ := choose_exp (Nat.card σ) hκ
  refine ⟨ξ, hx, ?_⟩
  obtain ⟨t,tn,ha⟩ := shrink_int p ‖a‖
  filter_upwards [ev (max ‖t‖ ‖(t : ℂ_[p])‖⁻¹)] with K ⟨kp,hr,n,ch,bp,cost⟩ sep d d1 P hp deg h
  obtain ⟨ht,it⟩ := max_le_iff.mp ch
  have k : 0 < K := by positivity
  rw [rpow_sub k, rpow_one]
  have run := padic_run hr n tn ha ht it le_rfl bp cost (rpow_le_self_of_one_le kp hκ.2.le)
    (a := a)
  -- reconcile ℤ-algebra instances
  rw [Subsingleton.elim (UniformSpace.Completion.algebra (PadicAlgCl p) ℤ
     : Algebra ℤ ℂ_[p]) (Ring.toIntAlgebra _)] at run
  exact run (fun Q ne sz => by simpa [rpow_sub k] using sep Q ne sz) d1 P hp deg h

end Heights

public theorem Balls.of_prerequisites : Balls :=
  ⟨Heights.balls_arch, fun _ _ => Heights.balls_padic⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

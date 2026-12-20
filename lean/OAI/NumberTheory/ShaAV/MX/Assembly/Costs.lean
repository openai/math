module

public import OAI.NumberTheory.ShaAV.MX.Assembly.Basic
public import OAI.NumberTheory.ShaAV.MX.Eval.Cost
import OAI.NumberTheory.ShaAV.MX.Eval.Short
import OAI.NumberTheory.ShaAV.MX.Assembly.Price

/-!
# Costs and sitewise properties of the transfers

These are the final cost bounds at the raw-transfer level, before
replication, clearing or calibration.
-/

namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets.Raw OAI.NumberTheory.RankCircuits EC Filter

variable [ArchTorusKit] [NNData] [NNTheory] [PathKit] [EvalKit] [MetricKit]
variable {X : AV} [X.Standard] [X.Algebraic] [NeZero X.g]

namespace Draw

variable {A : DynData X} {l : ℕ} (W : Draw A l)

omit [MetricKit] in
lemma gl {j : ℕ} (hj : A.GoodRI l W.m (W.n j) j (W.R j))
    {z : X} (hz : z ∈ A.Z) {q : Nat.Primes} (hq : q ∈ A.need)
    (e : ℂ ≃+* Cp q) (hs : evalSlack X (.fin e) = 1) :
    LocalGL e ((W.pack j).center z) := by
  rw [W.center_eq_mul]
  refine ⟨fun x y => ?_, hj.det z hz q hq e⟩
  rw [Matrix.mul_apply]
  change (World.fin e).v _ ≤ _
  apply le_trans ((World.fin e).v_sum _ _ zero_le_one ?_)
  · simp
  intro a _
  rw [map_mul]
  exact mul_le_one₀
    (A.pole.integral_atomEval hs (A.avoid q hq e _ W.dvd z hz) A.point_killed _ x a)
    ((World.fin e).v.nonneg _) (hj.integral q hq e a y)

lemma center_cost :
    ∀ᶠ j in atTop, ∀ z ∈ A.Z, Cost ((W.pack j).center z)
      (A.J l j * (A.T l : ℝ)^6 + evalConst X * A.J l j * (l + 1 + 4^l * X.height z)) := by
  filter_upwards [W.good, W.good_degree] with j hj hm z hz
  apply Cost.mono (A.pole.cost_static A.point_killed (A.rat z hz)
    (A.avoid_ne W.dvd hz) hm (by rw [hj.degree]; exact A.N_le ..) hj.cost)
  rw [← Nat.cast_add, hj.degree, ← mul_assoc (A.J l j : ℝ) (evalConst X),
    mul_comm (evalConst X)]

theorem sol_cost
    (hY : evalConst X ≤ A.u.Y)
    (hs : ∀ q ∈ A.need, ∀ e : ℂ ≃+* Cp q, evalSlack X (.fin e) = 1) :
    SolCost W.pack where
  static := by
    filter_upwards [W.good, W.identity, W.center_cost] with j hj hid hc
    exact {
      based := fun z hz p x y _ =>
        A.pole.coeff_pathEval_mem A.defined (fun i => A.rat _ (A.point_mem W.dvd i))
          (A.rat z hz) p.2.2.rat hj.rat _ x y _
      center := fun z _ => W.cc_eval j z
      still := fun z _ => W.eval_still j z
      identity := hid
      gl := fun _ hz q hq e => W.gl hj hz hq e (hs q hq e)
      price := fun S i hi σ => (hc _ ((A.valid S).mem i σ)).mono
        (A.price_switch (evalConst_nonneg X) hY i hi ((A.valid S).height i σ)) }
  tor hl := by
    filter_upwards [W.center_cost] with j hc t
    apply (hc _ (A.tor_mem t)).mono
    rw [A.height_tor t]
    exact A.price_tor (evalConst_nonneg X) hY W.dvd hl.ne
  formal hl := by
    refine ⟨axisSlope X A.b l, ?_⟩
    filter_upwards [W.good, W.good_degree, eventually_gt_atTop 0] with j hj hm hj' i
    apply (A.pole.cost_axis A.point_killed hm (by rw [hj.degree]; exact A.N_le ..)
      hj.cost hj' (i.cast A.dim)).mono
    rw [← Nat.cast_add, hj.degree, ← mul_assoc (A.J l j : ℝ) (evalConst X),
      mul_comm (A.J l j : ℝ) (evalConst X)]
    exact A.price_formal (evalConst_nonneg X) hY hl hj'
  growth z hz p := by
    obtain ⟨C, hC, hc⟩ := A.pole.cost_path A.point_killed (A.rat z hz)
      (A.avoid_ne W.dvd hz) p.2.1 p.2.2
    refine ⟨A.rate l * ((A.T l : ℝ)^6 + C) + C, ?_⟩
    filter_upwards [W.good, W.good_degree, eventually_gt_atTop 0] with j hj hm hj'
    apply (hc hm (by rw [hj.degree]; exact A.N_le ..) hj.cost hj').mono
    rw [← Nat.cast_add, hj.degree, mul_comm _ C]
    exact A.price_growth hC hj'

end Draw

public theorem costs (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g] :
    ∀ᶠ A in large X, ∀ l (W : Draw A l), SolCost W.pack := by
  filter_upwards [eventually_ge_Y X _, eventually_need X (evalSlack X).cofinite]
    with _ hY hs _ W using W.sol_cost hY hs

end SAV.MX

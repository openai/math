module
public import OAI.NumberTheory.ShaAV.Metric.Height
public import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.ShaFiniteness.Adelic.World

/-!
# Scaling absorbing local metric weights

Adapted from `ShaFiniteness.Green.Scale`.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Real

namespace SAV

private lemma Slack.finite_exceptional (s : Slack) :
    {p : Nat.Primes | ¬ ∀ e : ℂ ≃+* Cp p, s (.fin e) = 1}.Finite := s.cofinite

/-- Primes at which a slack factor isn't one. -/
def Slack.exceptional (s : Slack) : Finset Nat.Primes :=
  s.finite_exceptional.toFinset

lemma Slack.eq_one_of_notMem (s : Slack) {p : Nat.Primes} (hp : p ∉ s.exceptional)
    (e : ℂ ≃+* Cp p) : s (.fin e) = 1 :=
  (not_not.mp (mt s.finite_exceptional.mem_toFinset.mpr hp)) e

namespace AV

variable (X : AV)

/-- A rounding allowance at the exceptional primes. -/
@[expose] def scaleFee : ℝ :=
  ∑ p ∈ X.slack.exceptional, log p.val

lemma scaleFee_nonneg : 0 ≤ X.scaleFee :=
  Finset.sum_nonneg fun p _ => log_nonneg (by exact_mod_cast p.prop.one_lt.le)

variable [MetricKit] [X.Standard] [X.Algebraic] {K : Amb} {x : X}

lemma weight_realize (hx : X.Rat K x) {w : World} (hs : X.slack w = 1) :
    ∃ z ∈ K, w.v z = X.weight w x := by
  obtain ⟨i, hi⟩ := X.exists_peak w x
  exact ⟨_, K.inv_mem (hx i), by rw [map_inv₀, hi.eq, X.weight_eq hs]⟩

lemma exists_scale [NumberField K] (hX : X.Defined K) (hx : X.Rat K x) (n : ℕ) :
    ∃ z ∈ K, z ≠ 0 ∧ ∀ w : World,
      w.v z ≤ exp (winf (adelicCost K + n * X.height x + X.scaleFee) w) *
        X.weight w x ^ n := by
  let f (w : World) := -(n * log (X.weight w x))
  have hf : WFinite f := ((X.wFinite_log_weight hx.alg).const_mul _).neg
  have hsum : asum f = n * X.height x := by rw [asum_neg, asum_const_mul, height, mul_neg]
  have hc : ∀ w w', (place K w).abs = (place K w').abs → f w = f w' := by
    intro w w' h
    have hab (x) (hx : x ∈ K) : w.v x = w'.v x := by
      simpa only [place_abs] using DFunLike.congr_fun h (⟨x,hx⟩ : K)
    dsimp only [f]
    rw [hX.weight_eq hx hab]
  have hr : ∀ p ∉ X.slack.exceptional, ∀ e : ℂ ≃+* Cp p, ∃ z : K, ‖e z‖ = exp (f (.fin e)) := by
    intro p hp e
    obtain ⟨z,hz,hv⟩ := X.weight_realize hx (X.slack.eq_one_of_notMem hp e)
    refine ⟨⟨(z^n)⁻¹, K.inv_mem (K.pow_mem hz n)⟩, ?_⟩
    change (World.fin e).v ((z^n)⁻¹) = _
    rw [map_inv₀, map_pow, hv]
    dsimp only [f]
    rw [exp_neg, exp_nat_mul, exp_log (X.weight_pos ..)]
  obtain ⟨z,hz,h⟩ := exists_scaling K f hf hc _ hr
  refine ⟨z,z.property,by simpa,fun w => ?_⟩
  apply (h w).trans_eq
  rw [hsum, scaleFee]
  dsimp only [f]
  rw [sub_neg_eq_add, exp_add, exp_nat_mul, exp_log (X.weight_pos ..)]

end AV
end SAV

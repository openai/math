module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Wedge

/-! # The interior criterion for the label wedge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic

open XP Lab Euler Filter Topology

set_option autoImplicit false

variable {σ : Type} [Fintype σ] {a : ℚ} (ha : 0 < a)
include ha

private lemma nn {z : Option σ → ℝ} (pos : ∀ i, 0 < z (some i)) (lo : 0 < z none)
    (hi : z none < a * ∑ i, z (some i)) : (wedge σ a).cone.NN z := by
  classical
  have bound := lo.trans hi
  have : Nonempty σ := by
    cases isEmpty_or_nonempty σ
    · simp at bound
    · assumption
  have flat (b : ℚ) (m : ∀ i, duo (axis i) b ∈ wedge σ a) :
      (wedge σ a).cone.NN (duo (z ∘ some) (b * ∑ i, z (some i))) := by
    have h := NN.sum Finset.univ
      (fun i _ => ((wedge_full ha).nn (m i)).smul (pos i).le)
    convert h using 1
    ext i
    cases i with
    | some j => simp [axis_eq_single, Pi.single_apply, apply_ite Rat.cast]
    | none => simp [← Finset.sum_mul, mul_comm]
  let t := z none / (a * ∑ i, z (some i))
  have ht : t ≤ 1 := ((div_lt_one bound).mpr hi).le
  convert ((flat 0 (low_mem _)).smul (sub_nonneg.mpr ht)).add
    ((flat a (high_mem _)).smul (show 0 ≤ t from (div_pos lo bound).le)) using 1
  simp [sub_smul, t, div_mul_cancel₀ _ bound.ne']

lemma slope {z : Option σ → ℝ} (pos : ∀ i, 0 < z (some i)) (lo : 0 < z none)
    (hi : z none < a * ∑ i, z (some i)) : (wedge σ a).cone.Pos z := by
  apply pos_of_nn_nhds
  have near : ∀ᶠ x in 𝓝 z, x none < (a:ℝ) * ∑ i, x (some i) :=
    ContinuousAt.eventually_lt
      (by apply Continuous.continuousAt; fun_prop)
      (by apply Continuous.continuousAt; fun_prop) hi
  have all : ∀ᶠ x in 𝓝 z, ∀ i, 0 < x i := by
    refine eventually_all.mpr fun i =>
      ContinuousAt.eventually_lt continuousAt_const (by apply Continuous.continuousAt; fun_prop) ?_
    cases i
    · exact lo
    · exact pos _
  filter_upwards [all, near] with x xp xh
  exact nn ha (fun i => xp (some i)) (xp none) xh

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic

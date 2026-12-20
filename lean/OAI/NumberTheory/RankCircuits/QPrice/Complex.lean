module

public import OAI.NumberTheory.RankCircuits.QPrice.Bounds

/-!
# Archimedean specializations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

lemma width_ge_arch (p : QPrice S v false k) (hv : v 2 = 2)
    {s : Finset S} (hs : s.Nonempty) : k ≤ p.width s := by
  obtain ⟨a,ha⟩ := hs
  exact (p.width_singleton_arch hv a).ge.trans (p.width_mono (by simpa))

lemma soft_charge {I : Type} [Fintype I] (hk : 0 < k) {w : ℝ} (hw : 0 < w)
    (t : I → K) :
    soft w (fun i => scaleBot k (logBot (v (t i)))) =
      scaleBot w (logBot (∑ i, v (t i) ^ (k/w))) := by
  rw [soft, ite_eq_right hw.ne']
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl (fun i _ => ?_)))
  rw [scaleBot_scaleBot]
  rcases (v.nonneg (t i)).eq_or_lt with h | h
  · rw [← h, logBot_zero, scaleBot_bot, Real.zero_rpow (by positivity)]
    rfl
  · rw [Real.rpow_def_of_pos h, logBot_of_ne_zero h.ne', scaleBot_coe, expBot_coe,
      div_eq_inv_mul, mul_comm (Real.log _)]

lemma atom_arch {X : Type} [Fintype X] (p : QPrice S v false k)
    (hk : 0 < k) (hv : v 2 = 2) (a : S) (T : X → K) :
    p.val (Layout.atom a X) T = scaleBot k (logBot (∑ x, v (T x))) := by
  rw [p.val_atom, p.width_singleton_arch hv, soft_charge hk hk, div_self hk.ne']
  simp

lemma complex_kernel {X Y : Type} [Fintype X] [Fintype Y]
    {L : Layout S X} {M : Layout S Y} {T : X → ℂ} {U : Y → ℂ}
    (p : QPrice S (NormedField.toAbsoluteValue ℂ) false k)
    {c : ℝ} (hc : 0 ≤ c) {f : X × Y → ℂ} (hf : (L.prod M).Pure f)
    (hi : ∀ x, ∑ y, ‖f (x,y)‖ ≤ c)
    (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    p.val M U ≤ scaleBot k (logBot c) + p.val L T := by
  have e : NormedField.toAbsoluteValue ℂ (c : ℂ) = c := by
    change ‖(c : ℂ)‖ = _
    simp [abs_of_nonneg hc]
  rw [← e]
  refine p.bounded_kernel _ hf (fun x => ?_) h
  rw [e, ColumnBound.false_iff]
  exact hi x

end OAI.NumberTheory.RankCircuits.QPrice

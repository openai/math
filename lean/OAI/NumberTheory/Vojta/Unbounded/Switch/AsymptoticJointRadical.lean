module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
public import OAI.NumberTheory.Vojta.Unbounded.Switch.AsymptoticBounds
public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
import OAI.NumberTheory.Vojta.Unbounded.Switch.AlgebraicIndependence
import OAI.NumberTheory.Vojta.Unbounded.Switch.Evaluation

/-!
# Joint-radical bound in the asymptotic setting

No exceptional set issue: algebraic independence ensures
that the fixed polynomial is eventually nonzero.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Separated

open Filter OAI.NumberTheory.Transcendence.Arith

variable {ι : Type} [Fintype ι] {s : Stage} {z : ι → s.K}

private lemma avoids (hz : AlgebraicIndependent ℚ z) :
    ∀ᶠ t in s.u, (∀ i, s.ev (z i) t ≠ 0) ∧ (∀ i, s.ev (z i) t ≠ 1) := by
  refine (eventually_all.mpr (fun i => s.ev_ne_zero (hz.ne_zero i))).and
    (eventually_all.mpr fun i => ?_)
  have h : z i ≠ 1 := by simpa using ne_rat hz i 1
  filter_upwards [s.ev_ne_zero (sub_ne_zero.mpr h), s.ev_sub (z i) 1, s.ev_one]
    with t ht ht' ht''
  rwa [ht', ht'', sub_ne_zero] at ht

public lemma eventually_light (hz : AlgebraicIndependent ℚ z) :
    ∀ᶠ t in s.u, Gauge.Light (LinearForms.jointRad (fun i => s.ev (z i) t)) :=
  (avoids hz).mono fun _ ht => LinearForms.light_jointRad ht.1 ht.2

private lemma scale_bound (z : ι → s.K) :
    ∃ A, 0 < A ∧ ∀ᶠ t in s.u, (∑ i, height (s.ev (z i) t)) ≤ A * s.H t := by
  choose c hc using fun i => s.ev_height (z i)
  refine ⟨max 1 (∑ i, c i), zero_lt_one.trans_le (le_max_left ..), ?_⟩
  filter_upwards [eventually_all.mpr hc, s.tends.eventually (eventually_ge_atTop 0)] with t ht ht'
  refine (Finset.sum_le_sum (fun i _ => ht i)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) ht'

public lemma joint_bound (hj : LinearForms.JointRadicalBound) (hc : NegligibleFieldCost s.u s.H s.F)
    (hz : AlgebraicIndependent ℚ z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in s.u, (∑ i, height (s.ev (z i) t)) ≤
      Gauge.mean (LinearForms.jointRad (fun i => s.ev (z i) t)) + ε * s.H t := by
  obtain ⟨A, hA, hscale⟩ := scale_bound z
  let η := (ε / 2) / A
  have hη : 0 < η := div_pos (half_pos hε) hA
  obtain ⟨P, hP, hj⟩ := hj ι η hη
  choose! C hC using hj
  have hzP : MvPolynomial.aeval z P ≠ 0 :=
    fun he => hP (hz (he.trans (map_zero _).symm))
  obtain ⟨u, hu, hc⟩ := hc
  filter_upwards [hc (fun r => C r / (ε / 2)), avoids hz, s.ev_ne_zero hzP, s.ev_aeval_mv z P,
    hscale] with t ht ht0 htP he hb
  rw [he] at htP
  have h := hC (u t) (hu t) (s.F t) _ htP ht0.1 ht0.2
  have hg := mul_le_mul_of_nonneg_left hb hη.le
  rw [← mul_assoc, show η * A = ε / 2 from div_mul_cancel₀ _ hA.ne'] at hg
  rw [div_mul_eq_mul_div, div_le_iff₀' (half_pos hε)] at ht
  linarith only [h, hg, ht]

end OAI.NumberTheory.Vojta.Unbounded.Switch.Separated

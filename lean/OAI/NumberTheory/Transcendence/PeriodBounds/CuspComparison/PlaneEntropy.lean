module

public import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.GridEntropy
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalBounds

/-! # Entropy from plane second moment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

open ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic
open scoped UpperHalfPlane
open scoped OAI.NumberTheory.Transcendence.Schanuel

variable {X : Type} {k C : ℝ}

def ink (n : Plane ℤ) := ‖inc n‖ ^ 2

lemma plane_entropy (p : Law X) (f : X → Plane ℤ) (hk : 1 ≤ k) :
    p.H f ≤ Real.log k + 8 + (2/k) * p.avg (fun i => ink (f i)) := by
  refine (p.H_pi_le f).trans ?_
  calc
    _ ≤ ∑ _j : Bool, (Real.log (√k) + 4 + k⁻¹ * p.avg (fun i => ink (f i))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h := OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.H_floor p (fun i => (f i j:ℝ)) (Real.one_le_sqrt.mpr hk)
      simp only [Int.floor_intCast, Real.sq_sqrt (zero_le_one.trans hk)] at h
      refine h.trans ?_
      gcongr
      refine Law.avg_mono _ fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (inc (f i)) j) 2
    _ = _ := by rw [Real.log_sqrt (zero_le_one.trans hk)]; simp; ring

private lemma entropy_sub_aux (s : Finset (Plane ℤ)) (z : 0 ∉ s)
    {m : Plane ℤ → ℝ} (nn : ∀ n, 0 ≤ m n) (sum : ∑ n ∈ s, m n ≤ 1)
    (ms : ∑ n ∈ s, m n * ink n ≤ C*k) (hk : 1 ≤ k) :
    ∑ n ∈ s, Real.negMulLog (m n) ≤ Real.log k + 8 + 2*C := by
  classical
  let w n := if n ∈ s then m n else if n = 0 then 1 - ∑ n ∈ s, m n else 0
  let p := Law.ofWeights (insert 0 s) w
    (by intro n; unfold w; split_ifs <;> simp [*])
    (by intro n; unfold w; split_ifs; exact nn _; exact sub_nonneg.mpr sum; rfl)
    (by
      rw [Finset.sum_insert z, Finset.sum_congr rfl (g := m) (fun _ h => ite_eq_left h)]
      simp [w,z])
  have mem {n} (h : n ∈ s) : p.weight n = m n := ite_eq_left h
  have sup : p.supp ⊆ insert 0 s := by
    intro n h
    by_contra g
    simp only [Finset.mem_insert, not_or] at g
    exact Law.mem_supp.mp h (by simp [p,w,g])
  have avg : p.avg ink ≤ C*k := by
    rw [p.avg_eq_sum _ sup, Finset.sum_insert z]
    have : ink 0 = 0 := by simp [ink]; ext; simp [inc]
    rw [this, smul_zero, zero_add]
    refine le_trans (Finset.sum_le_sum ?_) ms
    intro i h; rw [smul_eq_mul, mem h]
  calc
    _ ≤ p.H id := by
      rw [p.H_id, Law.ent, p.avg_eq_sum _ sup, Finset.sum_insert z]
      refine le_add_of_nonneg_of_le ?_ (Finset.sum_le_sum ?_)
      · exact mul_nonneg (p.nonneg _) (neg_nonneg.mpr (Real.log_nonpos (p.nonneg _) (p.weight_le_one _)))
      · intro i h; rw [smul_eq_mul, mem h]; simp [Real.negMulLog]
    _ ≤ _ := by
      apply (plane_entropy p id hk).trans
      rw [← show (2/k)*(C*k)=2*C by field_simp]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left avg (by positivity))

lemma entropy_sub {m : Plane ℤ → ℝ} (nn : ∀ n, 0 ≤ m n)
    (sum : ∀ s : Finset _, ∑ n ∈ s, m n ≤ 1)
    (ms : ∀ s : Finset _, ∑ n ∈ s, m n * ink n ≤ C*k) (hk : 1 ≤ k) :
    (Summable fun n => Real.negMulLog (m n)) ∧
    (∑' n, Real.negMulLog (m n)) ≤ Real.log k + 9 + 2*C := by
  classical
  have h n : 0 ≤ Real.negMulLog (m n) :=
    Real.negMulLog_nonneg (nn n) (by simpa using sum {n})
  have sm (s : Finset (Plane ℤ)) :
      ∑ n ∈ s, Real.negMulLog (m n) ≤ Real.log k + 9 + 2*C := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg
      (show s ⊆ insert 0 (s.erase 0) by
        intro x hx
        simp only [Finset.mem_insert,Finset.mem_erase]
        exact (eq_or_ne x 0).imp_right (fun h => ⟨h,hx⟩)) (fun _ _ _ => h _)).trans
    have z := Finset.notMem_erase (a := (0 : Plane ℤ)) (s := s)
    rw [Finset.sum_insert z]
    linarith [Real.negMulLog_le_one_sub_self (nn 0), nn 0,
      entropy_sub_aux _ z nn (sum _) (ms _) hk]
  have summ := summable_of_sum_le h sm
  exact ⟨summ, le_of_tendsto' summ.hasSum sm⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

module
public import OAI.NumberTheory.Transcendence.Exponential.ME.Lindemann
import OAI.NumberTheory.Transcendence.Arith.Scl

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

private lemma iterated {P : Param → Prop}
    (h : ∀ᶠ z : ℕ in atTop, ∀ᶠ m : ℕ in atTop, P (z,m)) :
    ∀ᶠ p in large, P p := h

public theorem ArcEstimates.assemblyStep : ArcEstimates := by
  apply iterated
  generic_point z =>
    generic_point m =>
      refine ⟨Real.sqrt z * (z:ℝ)^2 * k (z,m), ?_⟩
      constructor <;> dsimp only [y, depth, k, L, d, total]
      all_goals scl only

private theorem counts (da dk : ℕ) (ha : 0 < da) (hk : 0 < dk) (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ p : Param in large, p.CountCondition da dk A (Real.exp ((dk+1 : ℝ) * p.budget)) := by
  apply iterated
  generic_point z =>
    generic_point m =>
      let p : Param := (z,m)
      let K := Real.exp ((dk+1 : ℝ) * p.budget)
      have hjet : 0 < p.jetBound A ∧ p.jetBound A ≤ p.size := by
        dsimp only [p, jetBound, src, H, tests, D, total, d, depth, size, k, L]
        scl only [hA]
      have he : 0 < p.entryBound A K ∧
          p.entryBound A K ≤ Real.exp ((z:ℝ)^5 * p.k) := by
        dsimp only [entryBound, K, p, outer, M, D, total, d, budget, size, k, L] at hjet ⊢
        scl only [hk, hA, hjet]
      change p.CountCondition da dk A K
      have nv : 0 < p.nvar ∧ p.nvar ≤ p.size := by
        dsimp only [p, nvar, ncol, d, size, k, L]
        scl only
      have ratio : 0 < p.nrow ∧ (p.nrow : ℝ) * (z:ℝ)^5 ≤ 100 * p.nvar := by
        dsimp only [p, nrow, src, H, tests, depth, M, D, total, nvar, ncol, d, k, L]
        scl only
      have base :
          0 ≤ 4 * (p.nvar * (p.entryBound A K * p.size)) + 1 ∧
          4 * (p.nvar * (p.entryBound A K * p.size)) + 1 ≤
            Real.exp (2 * (z:ℝ)^5 * p.k) := by
        have kh : 1 ≤ p.k := by dsimp only [p, k, L]; scl only
        dsimp only [size, p] at he nv kh ⊢
        scl only [he, nv, kh]
      unfold CountCondition
      refine lt_of_le_of_lt (pow_le_pow_left₀ base.1 base.2 _) ?_
      dsimp only [size]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_lt_exp]
      have nv' := nv.1
      have kh : 0 < p.k := by dsimp only [p, k, L]; scl only
      dsimp only [p] at kh nv' ratio ⊢
      scl only [ha, hk, kh, nv', ratio]

private theorem jet_est (a0 : ℝ) (ha : 1 ≤ a0) :
    ∀ᶠ p : Param in large,
      let E := jetErr (a0 * (p.D+1 : ℝ)) p.precision p.H p.D p.tests p.L
      0 < E ∧ E ≤ p.goal ^ 2 := by
  apply iterated
  generic_point z =>
    generic_point m =>
      let p : Param := (z,m)
      let A := a0 * (p.D+1 : ℝ)
      let err := Real.exp A * (A^p.H * (Real.exp p.H / (p.H:ℝ)^p.H) * 2)
      have he : 0 < err ∧ err ≤ p.goal ^ 4 := by
        dsimp only [err, A, p, D, total, d, goal, H, k, L]
        scl only [ha]
      let core := 2^p.D * (p.precision + err)
      have hc : 0 < core ∧ core ≤ p.goal ^ 3 := by
        dsimp only [core, p, precision, goal, D, total, d, k, L] at he ⊢
        scl only [he]
      change
        let E := (p.L+1 : ℝ)^p.L * ((p.D+1 : ℝ)^p.tests * core)
        0 < E ∧ E ≤ p.goal ^ 2
      dsimp only [p, D, total, d, tests, depth, goal, k, L] at hc ⊢
      scl only [hc]

public theorem AuxEstimates.assemblyStep : AuxEstimates where
  count := counts
  transfer c hc V hv a := by
    obtain ⟨a0, ha, h0⟩ : ∃ a0 : ℝ, 1 ≤ a0 ∧ ‖a‖ ≤ a0 := ⟨_, le_max_left .., le_max_right ..⟩
    refine (jet_est a0 ha).mp (iterated ?_)
    generic_point z =>
      have hz := hv z
      generic_point m =>
        let p : Param := (z,m)
        intro he
        refine ⟨a0 * (p.D+1 : ℝ),
          mul_le_mul_of_nonneg_right h0 (by positivity), ?_⟩
        have ho : 0 < p.outer (V z) ∧ p.outer (V z) ≤ p.size := by
          dsimp only [outer, p, D, total, d, size, k, L]
          scl only [hz]
        constructor
        · dsimp only [size, testSize, D, total, d, tests, depth, k, L]
          scl only
        · dsimp only [H, L]; scl only
        · dsimp only [p, D, total, d, H, L]; scl only [ha]
        · dsimp only [p, ncol, d, size, goal, k, L] at ho he ⊢
          scl only [ho, he]
        · dsimp only [depth]; scl only [hc]
        · dsimp only [p, ncol, d, testSize, size, goal, depth, M, k, L] at ho ⊢
          scl only [hc, ho]

private theorem lw_small (j D : ℕ) (hj : 0 < j) (hd : 0 < D) (R : ℝ) (hr : 1 ≤ R) :
    ∀ᶠ p : Param in large, ∀ T tiny : ℝ, 1 ≤ T → T ≤ Real.exp ((p.k : ℝ) / p.1) →
      0 < tiny → tiny ≤ p.goal →
      LW.Small j D p.L R T tiny := by
  apply iterated
  generic_point z =>
    generic_point m =>
      let p : Param := (z,m)
      have hf : Real.exp ((p.k : ℝ) / 4) ≤ (p.L.factorial : ℝ) := by
        have he := Real.pow_div_factorial_le_exp p.L (by positivity) p.L
        have hp := p.L.factorial_pos
        dsimp only [p, k, L] at hp he ⊢
        scl only [hp, he]
      intro T tiny hT hT' ht ht'
      dsimp only [LW.Small, LW.cost]
      apply lt_of_lt_of_le _ hf
      rw [← add_halves (Real.exp ((p.k : ℝ) / 4))]
      apply add_lt_add
      · dsimp only [p, goal, k, L] at ht' ⊢
        scl only [hj, hd, hr, ht, ht']
      · dsimp only [p, k, L] at hT' ⊢
        scl only [hj, hd, hr, hT, hT']

public theorem LWEstimates.assemblyStep : LWEstimates := by
  intro i K D d hi hk hD hd B hb
  have hr : 1 ≤ 1 + K*B := le_add_of_nonneg_right (by positivity)
  refine (lw_small (i^K) D (by positivity) hD _ hr).mp (iterated ?_)
  generic_point z =>
    generic_point m =>
      intro h
      unfold LW.Inequality
      apply h
      · dsimp only [budget, k, L]
        scl only [hi, hk, hd]
      · dsimp only [budget, k, L]
        scl only [hi, hk, hd]
      · unfold precision LW.crude
        positivity
      · dsimp only [budget, precision, LW.crude, goal, k, L]
        scl only [hi, hk, hd, hb]

end OAI.NumberTheory.Transcendence.Exponential.ME

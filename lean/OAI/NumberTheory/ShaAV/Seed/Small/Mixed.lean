module

public import OAI.NumberTheory.ShaAV.Seed.Small.API
import OAI.NumberTheory.ShaAV.Seed.Small.MixedLine
import OAI.NumberTheory.ShaAV.Metric.Clear

/-!
# Mixed sections over a local field

Normalize using peak coordinates for two auxiliary points rational over
the local field, and clear slack uniformly.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits.EC

namespace SAV.SeedSmall

theorem mixed_local [MetricKit] (X : AV) [X.Standard] [X.Algebraic]
    (F : Amb) (d : X.Defined F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (T : Twist (X.auto d)), T.Killed n →
      ∀ (p : Nat.Primes) (e : Pad p),
      ∃ (m : Fin 6 → ℕ) (b : Fin 6 → X) (f : (Fin 6 → X.ι) → X → ℂ),
        m 0 = 1 ∧ (∀ j, m j ≤ n) ∧ b 0 = 0 ∧ (∀ j, X.Rat (F ⊔ padQ e) (b j)) ∧
        (∀ i, f i ∈ X.sec n 1) ∧ (∀ i, Covariant T.actAll (F ⊔ padQ e) (f i)) ∧
        (∀ x, ∃ a : ℂ, ∀ i, f i x =
          a * ∏ j, X.coord (m j • (T.ctr e - x) + b j) (i j)) ∧
        (∀ i x, X.fee n 1 (.fin e) (f i) x ≤ 1) ∧
        (∀ x, ∃ i, C⁻¹ ≤ X.fee n 1 (.fin e) (f i) x) := by
  obtain ⟨a, ha, hclear⟩ := (X.slack ^ 8).clear
  refine ⟨a * X.slack.bound ^ 8,
    mul_pos (by exact_mod_cast ha) (pow_pos X.slack.bound_pos _), ?_⟩
  intro n hn T hk p e
  obtain ⟨S⟩ := Shape.exists hn
  let K := F ⊔ padQ e
  have d' : X.Defined K := d.mono le_sup_left
  let c := T.ctr e
  let y := n • c
  let w : World := .fin e
  have hc : T.Defined K c := (T.defined_ctr e).mono le_sup_right
  have hy : X.Rat K y := by
    refine (X.auto_defined_of_le d (show F ≤ K from le_sup_left)).mp (fun g hg => ?_)
    have h := congrArg (n • ·) (hc g hg)
    rwa [T.act_apply, smul_add, hk, zero_add, ← (X.auto d).act_nsmul] at h
  obtain ⟨j, hj⟩ := X.exists_peak w y
  obtain ⟨k, hk'⟩ := X.exists_peak w (n • y)
  let z : ℂ := a * (X.coord y j / X.coord (n • y) k)
  have hz : z ∈ K := K.mul_mem (K.natCast_mem _) (K.div_mem (hy j) (d'.rat_nsmul n hy k))
  let f (i : Fin 6 → X.ι) (x : X) := z * S.raw i (c-x) y
  have fee (i : Fin 6 → X.ι) (x : X) :
      X.fee n 1 w (f i) x =
        w.v (a : ℂ) * (X.size w y / X.size w (n • y) * w.v (S.raw i (c-x) y) *
          X.weight w (y - n • (c-x))) := by
    have E : y - n • (c-x) = n • x := by rw [smul_sub]; exact sub_sub_cancel _ _
    unfold AV.fee f z AV.meter
    rw [map_mul, map_mul, map_div₀, hj.eq, hk'.eq, pow_one, E]
    ring
  refine ⟨S.m, fun r => -(Shape.t n r • y), f, rfl, S.m_le hn,
    by simp [Shape.t], fun r => d'.rat_neg (d'.rat_nsmul _ hy),
    fun i => (X.sec n 1).smul_mem z (S.raw_mem i c), ?_, ?_, ?_, ?_⟩
  · intro i g hg x
    let g' : fixer F := ⟨g,hg.mono le_sup_left⟩
    have hdx : X.act g (c-x) = c - T.actAll g x := by
      rw [T.actAll_eq (hg.mono le_sup_left)]
      have E := T.sub_act g' c x
      rw [hc g' hg] at E
      exact E.symm
    unfold f
    rw [map_mul, hg z hz, ← S.raw_act (d' hg), hdx, hy.act hg]
  · intro x
    refine ⟨z * S.frame (c-x) y, fun i => ?_⟩
    simp only [f, Shape.raw, Shape.factor, sub_eq_add_neg, mul_assoc, c]
  · intro i x
    rw [fee]
    exact (mul_le_mul_of_nonneg_left (S.raw_upper w i _ _) (w.v.nonneg _)).trans (hclear e)
  · intro x
    obtain ⟨i, hi⟩ := S.raw_lower w (c-x) y
    refine ⟨i, ?_⟩
    rw [fee]
    mist only [hi, X.slack.le_bound w, w.v_nat_both a ha.ne']

end SAV.SeedSmall

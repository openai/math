module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Tile
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Sparse unresolved ratio tiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open MeasureTheory.Langlands

open _root_.MeasureTheory Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    (M : ThinMesh G)


open Filter LieAlg
open scoped Topology

omit [MeasurableSpace G] [BorelSpace G] in
lemma local_zip :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ X Y : LieAlg G,
      ‖X‖ ≤ (2:ℝ)⁻¹ ^ n → ‖Y‖ ≤ (2:ℝ)⁻¹ ^ n →
      ∃ Z, ‖Z‖ ≤ c * (2:ℝ)⁻¹ ^ n ∧ exp Z = exp X * exp Y := by
  obtain ⟨c,k,q⟩ := (hasFDerivAt_bch (G := G)).isBigO_sub.exists_pos
  have t : Tendsto (fun z : LieAlg G × LieAlg G => exp z.1 * exp z.2)
      (𝓝 0) (𝓝 1) := by
    simpa using! ((continuous_exp.comp continuous_fst).mul (continuous_exp.comp continuous_snd)).tendsto
      (0 : LieAlg G × LieAlg G)
  obtain ⟨r,p,b⟩ := Metric.eventually_nhds_iff.mp
    (q.bound.and (t.eventually eventually_exp_log))
  have a : Tendsto (fun n : ℕ => (2:ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨c,k,?_⟩
  filter_upwards [a.eventually (gt_mem_nhds p)] with n h X Y x y
  have le : ‖(X,Y)‖ ≤ (2:ℝ)⁻¹ ^ n := max_le x y
  obtain ⟨l,e⟩ := b (show dist (X,Y) 0 < r by rw [dist_zero_right]; exact le.trans_lt h)
  simp only [Prod.fst_zero,Prod.snd_zero,exp_zero,one_mul,log_one,sub_zero] at l
  exact ⟨_,l.trans (mul_le_mul_of_nonneg_left le k.le),e⟩

lemma dark_tube (e : Set G) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      dark M n (ratio ⁻¹' e) ⊆ ratio ⁻¹' boundaryTube e (c * (2:ℝ)⁻¹ ^ n) := by
  obtain ⟨c,k,b⟩ := local_zip (G := G)
  refine ⟨c,k,?_⟩
  filter_upwards [b] with n b
  intro x d
  obtain ⟨y,a,h⟩ := dark_change _ _ _ d
  obtain ⟨X,l,u⟩ := M.small _ _ _ (M.mem_index ..) _ a.1
  obtain ⟨Y,m,v⟩ := M.small _ _ _ (M.mem_index ..) _ a.2
  obtain ⟨Z,p,q⟩ := b X (-Y) l (by simpa using m)
  have r : ratio x * exp (Ad x.2 Z) = ratio y := by
    rw [exp_Ad,q,exp_neg,ratio,ratio,← u,← v]
    simp [mul_assoc]
  exact boundaryTube_of_change (Ad x.2 Z) (by rwa [norm_Ad]) (by rw [r]; exact h)

private lemma fast (B : ℝ) {c γ : ℝ} (p : 0 < c) (g : 0 < γ) :
    Summable (fun n : ℕ => (n+2 : ℝ) * (B * (c * (2:ℝ)⁻¹ ^ n) ^ γ)) := by
  have a : ‖(2:ℝ)⁻¹ ^ γ‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) g
  refine (((summable_pow_mul_geometric_of_norm_lt_one 1 a).add
    ((summable_pow_mul_geometric_of_norm_lt_one 0 a).mul_left 2)).mul_left
    (B * c ^ γ)).congr fun n => ?_
  rw [Real.mul_rpow p.le (by positivity), ← Real.rpow_natCast_mul (by positivity),
    mul_comm (n:ℝ) γ,Real.rpow_mul_natCast (by positivity)]
  ring

lemma faint {e : Set G} (he : HasThinBoundary e) :
    ∃ W : ℕ → Set G, (∀ n, MeasurableSet (W n)) ∧
      (∀ n, dark M n (ratio ⁻¹' e) ⊆ ratio ⁻¹' W n) ∧
      Summable (fun n : ℕ => (n+2 : ℝ) * (haarProb G).real (W n)) := by
  obtain ⟨B,γ,h⟩ := he
  obtain ⟨c,p,t⟩ := dark_tube M e
  obtain ⟨N,a⟩ := eventually_atTop.1 t
  refine ⟨fun n => if N ≤ n then boundaryTube e (c * (2:ℝ)⁻¹ ^ n) else univ,fun n => ?_,
    fun n => ?_,(fast B p h.pos).of_norm_bounded_eventually_nat ?_⟩
  · dsimp only; split; exact (isCompact_boundaryTube ..).measurableSet; exact .univ
  · dsimp only; split; exact a n ‹_›; simp
  · filter_upwards [eventually_ge_atTop N] with n l
    rw [ite_eq_left l,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (h.bound (by positivity)) (by positivity)
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

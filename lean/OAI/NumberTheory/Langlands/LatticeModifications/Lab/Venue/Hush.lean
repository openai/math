module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds

/-!
# Norm approximation of charges

Only elementary estimates; we will use no completeness assumption
on the space of charges.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter Topology

/-- A limit identity survives weighted approximation when the sampled weights stay bounded. -/
theorem tendsto_of_funded
    {α I : Type*} {l : Filter I} (x : I → α) (y : α)
    (mass : α → ℝ) (B : ℝ) (bdd : ∀ᶠ i in l, mass (x i) ≤ B)
    {p : α → ℂ}
    (ap : ∀ ε : ℝ, 0 < ε → ∃ q : α → ℂ, Tendsto (fun i => q (x i)) l (𝓝 (q y)) ∧
      ∀ z, ‖p z - q z‖ ≤ ε * mass z) :
    Tendsto (fun i => p (x i)) l (𝓝 (p y)) := by
  let M := max (max B (mass y)) 1
  have hm : 0 < M := lt_of_lt_of_le one_pos (le_max_right ..)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := δ / 3 / M
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨q, hq, c⟩ := ap ε he
  have near (z) (hz : mass z ≤ M) : dist (p z) (q z) ≤ δ / 3 := by
    rw [dist_eq_norm]
    exact (c z).trans ((mul_le_mul_of_nonneg_left hz he.le).trans_eq
      (div_mul_cancel₀ _ hm.ne'))
  filter_upwards [bdd, Metric.tendsto_nhds.mp hq (δ / 3) (by positivity)] with i hi d
  have nx := near (x i) (hi.trans ((le_max_left ..).trans (le_max_left ..)))
  have ny := near y ((le_max_right ..).trans (le_max_left ..))
  rw [dist_comm] at ny
  linarith [dist_triangle (p (x i)) (q (x i)) (p y), dist_triangle (q (x i)) (q y) (p y)]

/-- Likewise for a property closed on each bounded slice. -/
theorem closed_of_funded
    {α : Type*} (mass : α → ℝ) (m : ∀ z, 0 ≤ mass z)
    {P : (α → ℂ) → Prop}
    (bounded : ∀ q, P q → ∃ K, ∀ z, ‖q z‖ ≤ K * mass z)
    (closed : ∀ K, IsClosed {q | P q ∧ ∀ z, ‖q z‖ ≤ K * mass z})
    {p : α → ℂ}
    (ap : ∀ ε : ℝ, 0 < ε → ∃ q : α → ℂ, P q ∧ ∀ z, ‖p z - q z‖ ≤ ε * mass z) :
    P p := by
  obtain ⟨r, hr, b⟩ := ap 1 one_pos
  obtain ⟨K, k⟩ := bounded _ hr
  let l := 𝓝[>] (0:ℝ)
  have ev : ∀ᶠ ε in l, 0 < ε ∧ ε ≤ 1 :=
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos))
  classical
  choose! q hq c using ap
  have t : Tendsto q l (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro z
    apply tendsto_iff_dist_tendsto_zero.mpr
    have t : Tendsto (fun ε => ε * mass z) l (𝓝 0) := by
      simpa only [l, id, zero_mul] using
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto id l (𝓝 0)).mul_const (mass z)
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ t
    filter_upwards [ev] with ε he
    rw [dist_comm, dist_eq_norm]
    exact c ε he.1 z
  refine ((closed (K + 2)).mem_of_tendsto t ?_).1
  filter_upwards [ev] with ε he
  refine ⟨hq _ he.1, fun z => ?_⟩
  have d := (c ε he.1 z).trans (mul_le_mul_of_nonneg_right he.2 (m z))
  rw [norm_sub_rev] at d
  linarith [b z, k z, norm_le_norm_sub_add (p z) (r z),
    norm_le_norm_sub_add (q ε z) (p z)]

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

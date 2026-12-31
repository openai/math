module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Blot

/-!
# Variable-accuracy decompositions with low pulse error
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open scoped PTensor
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- Near-optimal cost decompositions, with dense constraint on the left. -/
public lemma exists_spread_dense (h : Dense S) (τ : E ⊗π[ℝ] E) {ε r : ℝ} (he : 0 < ε)
    (hr : ‖τ‖ < r) :
    ∃ (ι : Type) (_ : Fintype ι) (u v : ι → E),
      (∀ i, u i ∈ S) ∧ dist (spread u v) τ < ε ∧ (∑ i, 2 * (‖u i‖ * ‖v i‖)) < r := by
  obtain ⟨_,⟨d,n⟩, t,rfl⟩ := mem_closure_iff_nhds.mp (PTensor.denseRange_ofTensor ℝ E E τ) _
    (inter_mem (Metric.ball_mem_nhds τ he)
      (show {x | ‖x‖ < r} ∈ 𝓝 τ from (continuous_norm.tendsto τ) (gt_mem_nhds hr)))
  change ‖_‖ < r at n
  rw [PTensor.norm_ofTensor] at n
  obtain ⟨_,⟨m,u,y,e,rfl⟩,k⟩ := exists_lt_of_csInf_lt (PTensor.costs_nonempty _) n
  choose a ha la using fun i => mem_closure_iff_seq_limit.mp (h (u i))
  let v := fun i => (2:ℝ)⁻¹ • y i
  have sp : spread u v = PTensor.ofTensor t := by
    rw [spread, ← e, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PTensor.ofTensor_tmul, ← map_nsmul]
    unfold v
    rw [two_smul, ← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
  have l : Tendsto (fun n => spread (fun i => a i n) v) atTop (𝓝 (spread u v)) :=
    tendsto_finsetSum _ fun i _ =>
      ((((PTensor.tmul ℝ).flip (v i)).continuous.tendsto _).comp (la i)).const_smul _
  rw [sp] at l
  have p := tendsto_finsetSum Finset.univ fun i _ => ((la i).norm.mul_const ‖v i‖).const_mul 2
  have q (i) : 2 * (‖u i‖ * ‖v i‖) = ‖u i‖ * ‖y i‖ := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  simp_rw [q] at p
  obtain ⟨n,b,c⟩ := ((l.eventually (Metric.isOpen_ball.mem_nhds d)).and
    (p.eventually (gt_mem_nhds k))).exists
  exact ⟨_,inferInstance,_,_,fun i => ha i n,b,c⟩

public lemma variable_spread (h : Dense S) (τ : E ⊗π[ℝ] E)
    (p : ℕ → E → ℝ) (hp : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 0))
    {K : ℝ} (k : 0 < K) (b : ∀ᶠ n in atTop, ∀ x, p n x ≤ K * ‖x‖)
    {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ n in atTop, ∀ ε : ℝ, 0 < ε →
      ∃ (ι : Type) (_ : Fintype ι) (u v : ι → E),
        (∀ i, u i ∈ S) ∧ dist (spread u v) τ < ε ∧ ∑ i, 2 * (p n (u i) * ‖v i‖) < δ := by
  obtain ⟨ι,_,u,v,s,d₀,_⟩ := exists_spread_dense h τ (div_pos (half_pos d) k)
    (lt_add_one _)
  have t : Tendsto (fun n => ∑ i, 2 * (p n (u i) * ‖v i‖)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => ((hp (u i)).mul_const ‖v i‖).const_mul 2
  filter_upwards [b,t.eventually (gt_mem_nhds (half_pos d))] with n bn tn
  intro ε e
  rw [dist_comm, dist_eq_norm] at d₀
  obtain ⟨ι',_,u',v',s',d₁,c'⟩ := exists_spread_dense h (τ - spread u v) e d₀
  refine ⟨ι ⊕ ι',inferInstance,Sum.elim u u',Sum.elim v v',
    fun i => by cases i with | inl i => exact s i | inr i => exact s' i,?_,?_⟩
  · rw [spread,Fintype.sum_sum_type,add_comm]
    change dist (spread u' v' + spread u v) τ < ε
    rw [← dist_add_right _ _ (spread u v), sub_add_cancel] at d₁
    exact d₁
  · rw [Fintype.sum_sum_type]
    apply (add_lt_add tn ?_).trans_eq (add_halves _)
    apply lt_of_le_of_lt _ ((lt_div_iff₀' k).mp c')
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm K, ← mul_assoc K]
    simp only [Sum.elim_inr]
    gcongr
    exact bn _

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align

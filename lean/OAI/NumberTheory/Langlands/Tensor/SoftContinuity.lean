module

public import OAI.NumberTheory.Langlands.Tensor.Calc

/-! # Joint continuity of soft maximum -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

open Filter Topology

variable {ι α : Type*} [Finite ι]

theorem tendsto_soft {l : Filter α} {w : ℝ} {f : ι → WithBot ℝ}
    {v : α → ℝ} {g : α → ι → WithBot ℝ}
    (hv : Tendsto v l (𝓝 w)) (hg : ∀ i, Tendsto (fun x => g x i) l (𝓝 (f i))) :
    Tendsto (fun x => soft (v x) (g x)) l (𝓝 (soft w f)) := by
  let := Fintype.ofFinite ι
  rcases le_or_gt w 0 with hw | hw
  · cases isEmpty_or_nonempty ι
    · simpa [soft_empty] using (tendsto_const_nhds (x := (⊥ : WithBot ℝ)))
    rw [tendsto_order]
    constructor
    · intro b hb
      obtain ⟨i,hi⟩ := Finite.exists_max f
      rw [soft_eq_of_max hw f i hi] at hb
      filter_upwards [(hg i).eventually (lt_mem_nhds hb)] with x hx
      exact lt_of_lt_of_le hx (le_soft ..)
    intro b hb
    have he : ∀ᶠ x in l, ∀ i, g x i + ↑(max (v x) 0 * Real.log (Nat.card ι)) < b := by
      rw [eventually_all]
      intro i
      apply ((hg i).add (WithBot.continuous_coe.continuousAt.tendsto.comp
        ((hv.max (tendsto_const_nhds (x := 0))).mul (tendsto_const_nhds
          (x := Real.log (Nat.card ι)))))).eventually (p := (· < b))
      simp only [max_eq_right hw, zero_mul, WithBot.coe_zero, add_zero]
      exact gt_mem_nhds ((le_soft w f i).trans_lt hb)
    filter_upwards [he] with x hx
    obtain ⟨i, hi⟩ := soft_exists (le_max_right (v x) 0) (g x)
    exact ((soft_parameter (le_max_left ..) _).trans hi).trans_lt (hx i)
  rw [soft_pos hw, finsum_eq_sum_of_fintype]
  have hm (i) : Tendsto (fun x => mass (v x) (g x i)) l (𝓝 (mass w (f i))) :=
    (continuous_wexp.tendsto _).comp (tendsto_mul_price (hv.inv₀ hw.ne') (hg i)
      (.inr (inv_pos.mpr hw)))
  apply (tendsto_mul_price hv ((continuous_wlog.tendsto _).comp
    (tendsto_finsetSum _ fun i _ => hm i)) (.inr hw)).congr'
  filter_upwards [hv.eventually (lt_mem_nhds hw)] with x hx
  rw [soft_pos hx, finsum_eq_sum_of_fintype]
  rfl

@[fun_prop]
theorem continuous_soft [TopologicalSpace α] {v : α → ℝ} {g : α → ι → WithBot ℝ}
    (hv : Continuous v) (hg : ∀ i, Continuous (fun x => g x i)) :
    Continuous (fun x => soft (v x) (g x)) :=
  continuous_iff_continuousAt.mpr fun x => tendsto_soft (hv.tendsto x) (fun i => (hg i).tendsto x)

end OAI.NumberTheory.Langlands.Tensor

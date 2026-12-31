module

public import OAI.Probability.Langlands.WeightedSep.API
import OAI.Probability.Langlands.WeightedSep.Assemble

/-!
# Weighted and uniform separation
-/

namespace OAI.Probability.Langlands.WeightedSep

open Real Filter _root_.Topology NumberTheory.Langlands.Separation

universe u v

public theorem weighted_of_normal {P : ClassPred.{u}}
    (h : UniformNormal P) : Weighted.{u,v} P := by
  exact weighted_step h

public theorem uniform_of_weighted {P : ClassPred.{u}} (hw : Weighted.{u,0} P) :
    Uniform P := by
  intro ε hε
  have lim : Tendsto (fun D : ℕ => log D) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim' : Tendsto (fun D : ℕ => log (log D) / log D) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lim
  filter_upwards [lim.eventually (eventually_ge_atTop 1),
    lim'.eventually (ge_mem_nhds (show 0 < (ε/4)^2 by positivity)),
    hw (ε/2) (by positivity) (1/4) (by norm_num) (by norm_num)] with D hD hδ h
  change 1 ≤ log D at hD
  change log (log D) / log D ≤ _ at hδ
  have hpos : 0 < log D := lt_of_lt_of_le zero_lt_one hD
  intro C _ _ _ _ hC hscale s hs _
  have budget (t : Finset (↥s)) : ∑ _i ∈ t, 1 / log D ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
      div_le_one hpos]
    exact le_trans (by exact_mod_cast (show t.card ≤ s.card by simpa using t.card_le_univ)) hs
  obtain ⟨E, F, hE, hF, _, hsw, _, _, halt⟩ :=
    h C hC hscale (↥s) Subtype.val (fun _ => 1 / log D) (fun _ => by positivity) budget
  refine ⟨E, F, hE, hF, by linarith, ?_⟩
  intro r hr
  let x := log (r.k / (1 / log D)) / log D
  let y := log r.k / log D
  have hk : (1:ℝ) ≤ r.k := by exact_mod_cast r.pos
  have hy : 0 ≤ y := div_nonneg (log_nonneg hk) hpos.le
  have e : x = y + log (log D) / log D := by
    dsimp [x, y]
    rw [one_div, div_inv_eq_mul, log_mul (by linarith) hpos.ne', add_div]
  have hx : 0 ≤ x := e.symm ▸ add_nonneg hy (div_nonneg (log_nonneg hD) hpos.le)
  have hh : √(x/(1+x)) ≤ √y + ε/4 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, le_trans (div_le_self hx (by linarith)) ?_⟩
    nlinarith [sq_sqrt hy, mul_nonneg (sqrt_nonneg y) hε.le]
  have hb : r.disp F ≤ ε/2 + 2 * √(x/(1+x)) := (halt ⟨r,hr⟩).1
  change _ ≤ ε + 2 * √y
  linarith

public theorem results : Results.{u} := by
  exact ⟨fun h => uniform_of_weighted (weighted_of_normal h), primitive_step⟩

end OAI.Probability.Langlands.WeightedSep

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Flash
public import OAI.NumberTheory.Langlands.Degree.HN

/-!
Sense strict slice prefix by finite-width flash
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Filter Topology
open scoped NNReal
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace flash

lemma secant (φ : Degree L) (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ c : ℝ≥0 in 𝓝[>] 0,
      φ.capacity ⊤ (t-c) - φ.capacity ⊤ t + c * rk (φ.hn.gt (-t)) < c * ε := by
  let := Ranked.metricSpace L
  have g : Tendsto (fun c : ℝ≥0 => -(t-c)) (𝓝[>] 0) (𝓝[>] (-t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((NNReal.continuous_coe.tendsto 0).mono_left (nhdsWithin_le_nhds
        (s := Set.Ioi 0))).const_sub t |>.neg
    · filter_upwards [self_mem_nhdsWithin] with _ h using
        neg_lt_neg (sub_lt_self _ (NNReal.coe_pos.mpr h))
  filter_upwards [self_mem_nhdsWithin,
    ((continuous_rk.tendsto _).comp ((φ.hn.tendsto_gt_right _).comp g)).eventually
      (lt_mem_nhds (sub_lt_self _ he))] with c h hc
  rw [Degree.capacity_top, Degree.capacity_top]
  have p := mul_lt_mul_of_pos_left hc (NNReal.coe_pos.mpr h)
  simp only [Function.comp_apply] at p
  linarith [(φ.opt_hn_gt (-(t-c))).secant (-t)]

lemma fence_reward (φ : Degree L) (t : ℝ) {a b} (h : a ≤ b) (x : RankIcc h) (r : ℝ≥0) :
    (φ + CutTilt.charges [(r,a),(r,b)]).reward (t+r) x.1 =
      φ.reward t x.1 + ↑(r * rk a) := by
  rw [Degree.add_charges_reward, φ.reward_shift _ t, add_assoc, ← EReal.coe_add]
  simp only [CutTilt.charge_cons, CutTilt.charge_nil, inf_eq_left.mpr x.upper,
    gap, inf_eq_right.mpr x.lower]
  congr 2
  ring

lemma point (φ : Degree L) (t : ℝ) {a b} (h : a ≤ b) ha hb {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ c : ℝ≥0 in 𝓝[>] 0, ∀ᶠ r : ℝ≥0 in atTop, ∀ u,
      |flash φ (t+r) [(r,a),(r,b)] c u -
        c * rdist ((φ.slice h ha hb).hn.gt (-t)).val u| ≤ c * ε := by
  let d := φ.slice h ha hb
  let x := d.hn.gt (-t)
  let w := d.capacity ⊤ t + ((φ a).toReal + t * rk a)
  have p (r : ℝ≥0) :
      ↑(w + (r:ℝ) * rk a) ≤
        (φ + CutTilt.charges [(r,a),(r,b)]).reward (t+r) x.val := by
    rw [fence_reward, hm.slice_reward h ha hb, Degree.reward_eq_net, d.net_hn_gt,
      ← Degree.capacity_top, ← EReal.coe_add, ← EReal.coe_add]
  filter_upwards [secant d t he] with c hc
  have g := ((hm.slice_limit h ha hb t).add (hm.slice_limit h ha hb (t-c)))
  have e : rk x = rk x.val - rk a := rfl
  rw [e] at hc
  filter_upwards [g.eventually (gt_mem_nhds (a := c * ε - c * rk x.val + 2*w)
    (by unfold w; linarith))] with r hr u
  refine (estimate φ _ _ _ (p r) u).trans ?_
  rw [add_sub_right_comm t]
  linarith

end flash
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

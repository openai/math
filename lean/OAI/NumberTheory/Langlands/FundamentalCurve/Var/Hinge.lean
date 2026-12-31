module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ParlorBasic
public import OAI.NumberTheory.Langlands.Degree.DegreeSlice
public import OAI.NumberTheory.Langlands.CutTilt.CutTiltNear

/-!
Pressure charges recover degrees and slice pressures
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Filter Topology
open scoped NNReal
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace hm
variable (φ : Degree L)

lemma nil (t : ℝ) : hm φ t [] = φ.capacity ⊤ t := by simp [hm]

lemma profit (J : CutTilt L) (t : ℝ) :
    hm φ t J = (φ + J.degree).profit (-(t-J.weightSum)) := by
  rw [← Degree.capacity_top, hm]
  exact EReal.coe_eq_coe_iff.mp (by
    rw [Degree.coe_capacity, Degree.coe_capacity, Degree.add_charges_reward_eq_degree])

lemma sup_offset {α : Type} (f : α → EReal) (b : ℝ) :
    (⨆ x, f x + ↑b) = (⨆ x, f x) + ↑b := by
  apply le_antisymm
  · exact iSup_le (fun x => add_le_add (le_iSup f x) le_rfl)
  apply EReal.add_le_of_le_sub
  refine iSup_le fun x => (EReal.le_sub_iff_add_le (.inl (by simp)) (.inl (by simp))).mpr ?_
  exact le_iSup (fun x => f x + ↑b) x

lemma fence (a b : L) (t : ℝ) (J : CutTilt L) :
    Tendsto (fun r : ℝ≥0 => (↑(hm φ (t+r) ((r,a)::(r,b)::J) - (r:ℝ) * rk a) : EReal))
      atTop (𝓝 ((φ + J.charges).optVal a b t)) := by
  have ht : Tendsto (fun r : ℝ≥0 => (r:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine (((φ + J.charges).tendsto_fence a b t).comp ht).congr (fun r => ?_)
  simp only [Function.comp_apply, (φ + J.charges).reward_fence_eq]
  rw [sub_eq_add_neg, EReal.coe_add, hm, Degree.coe_capacity,
    Degree.add_charges_penalize, Degree.add_charges_penalize]
  simp only [le_top, iSup_true]
  exact sup_offset _ _

/-- Pinning a cut, the capacity at width r penalized at cost 2r
(after subtracting the obvious rank term). -/
def pin (x : L) (r : ℝ≥0) :=
  hm φ r [(r,x),(r,x)] - r * rk x

lemma le_pin (x : L) (r : ℝ≥0) : φ x ≤ ↑(pin φ x r) := by
  let J : CutTilt L := [(r,x),(r,x)]
  have h := (φ + J.charges).reward_le_capacity (r:ℝ) (le_top (a := x))
  rw [Degree.add_charges_reward, Degree.reward, show J.charge x = 0 by simp [J],
    neg_zero, EReal.coe_zero, add_zero] at h
  rw [pin, EReal.coe_sub, EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact h

lemma pin_tendsto (x : L) :
    Tendsto (fun r => (↑(pin φ x r) : EReal)) atTop (𝓝 (φ x)) := by
  simpa [pin, Degree.optVal, Degree.reward] using fence φ x x 0 []

variable {φ}
lemma slice_reward {a b} (h : a ≤ b) ha hb (x : RankIcc h) (t : ℝ) :
    φ.reward t x.1 = (φ.slice h ha hb).reward t x + ↑((φ a).toReal + t * rk a) := by
  rw [Degree.reward_eq_net, Degree.reward_eq_net, Degree.net_slice]
  rw [← Degree.reward_eq_net, show φ.reward t a = ↑((φ a).toReal + t * rk a) by
    rw [Degree.reward, EReal.coe_add, φ.coe_of_ne_bot ha], EReal.sub_add_cancel]

lemma slice_optVal {a b} (h : a ≤ b) ha hb (J : CutTilt (RankIcc h)) (t : ℝ) :
    (φ + (J.refMap (·.1)).charges).optVal a b t =
      ↑(hm (φ.slice h ha hb) t J + ((φ a).toReal + t * rk a)) := by
  rw [EReal.coe_add, hm, Degree.coe_capacity]
  simp only [le_top, iSup_true]
  have sup (f : L → EReal) : (⨆ x ∈ Set.Icc a b, f x) = (⨆ x : RankIcc h, f x.1) :=
    le_antisymm (iSup₂_le fun x hx => le_iSup (fun x : RankIcc h => f x.1) ⟨x,hx.1,hx.2⟩)
      (iSup_le fun x => le_iSup₂_of_le x.1 ⟨x.lower,x.upper⟩ le_rfl)
  rw [← sup_offset, Degree.optVal, sup]
  refine iSup_congr fun x => ?_
  rw [Degree.add_charges_reward, Degree.add_charges_reward, add_right_comm ((φ.slice h ha hb).reward _ _),
    slice_reward h ha hb x]
  have g (y) : gap x y = gap x.val y.val := by
    change rk x.val - rk a - (rk (x.val ⊓ y.val) - rk a) = _
    rw [sub_sub_sub_cancel_right]; rfl
  simp only [CutTilt.charge, CutTilt.refMap, List.map_map, Function.comp_def, g]

lemma near (φ : Degree L) (t : ℝ) {J K : CutTilt L} {ε} (h : J.Near K ε) :
    |hm φ t J - hm φ t K| ≤ ε := by
  rw [profit, profit, show J.weightSum = K.weightSum by induction h <;> simp_all]
  exact h.abs_profit_sub_le ..

lemma slice_limit {a b} (h : a ≤ b) ha hb (t : ℝ) :
    Tendsto (fun r : ℝ≥0 => hm φ (t+r) [(r,a),(r,b)] - (r:ℝ) * rk a)
      atTop (𝓝 ((φ.slice h ha hb).capacity ⊤ t + ((φ a).toReal + t * rk a))) := by
  rw [← EReal.tendsto_coe, ← hm.nil, ← slice_optVal]
  exact fence ..

end hm
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

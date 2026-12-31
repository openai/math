module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTangent

import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.PPTerm.CostTopology
import OAI.NumberTheory.Langlands.RawPP.Length.Mono.CostBound
import OAI.NumberTheory.Langlands.CutsGap
import Mathlib.Topology.Algebra.Order.Field

/-!
# Uniformity at short duration

Assume:
* a tangent at each address;
* normalized distance of projections is continuous in the address
  (fixed duration);
* normalized distance is monotone in duration.

We deduce automatically:
* joint continuity of the residue,
* uniform matching over compact address sets,
* uniform short-duration limits for all PP term values.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open Filter Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}
variable {Ω : Type} [TopologicalSpace Ω]

public structure Tangents (p : Ω → ℝ → WinRead S) (H : S.Sub)
    (r : Ω → ∀ {X}, S.pred X → S.pred X) : Prop where
  atPt (z) : Tangent (p z) H (r z)
  cont (d) {X} (x y : S.pred X) :
    Continuous fun z => dist ((p z d).sp x) ((p z d).sp y)
  mono (z) {X} (x y : S.pred X) {a b : ℝ} : 0 < a → a ≤ b →
    dist ((p z a).sp x) ((p z a).sp y) / a ≤ dist ((p z b).sp x) ((p z b).sp y) / b

namespace Tangents

variable {p : Ω → ℝ → WinRead S} {H : S.Sub} {r : Ω → ∀ {X}, S.pred X → S.pred X}
variable (h : Tangents p H r)
include h

public theorem lower (z) (x : S.pred X) {y : S.pred X} (hy : H.mem y)
    {d} (hd : 0 < d) :
    dist (r z x) y ≤ dist ((p z d).sp x) ((p z d).sp y) / d := by
  let g := h.atPt z
  suffices dist (r z x) y ≤ 0 + dist ((p z d).sp x) ((p z d).sp y) / d by simpa
  have he : Tendsto (fun a => dist ((p z a).sp x) ((p z a).sp (r z x)) / a)
      (𝓝[>] 0) (𝓝 0) := g.matches' x
  refine ge_of_tendsto (he.add_const _) ?_
  filter_upwards [Ioc_mem_nhdsGT hd] with a ha
  calc
    _ = dist ((p z a).sp (r z x)) ((p z a).sp y) / a := by
      rw [(g.lights _).dist_sp (g.good _) (g.mem x) hy, max_eq_left ha.1.le,
        mul_div_cancel_left₀ _ ha.1.ne']
    _ ≤ _ := by
      apply le_trans _ (add_le_add le_rfl (h.mono z x y ha.1 ha.2))
      rw [← add_div, dist_comm _ ((p z a).sp (r z x))]
      exact div_le_div_of_nonneg_right (dist_triangle ..) ha.1.le

private theorem slot (z : Ω) (x : S.pred X) (ε : ℝ) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t in 𝓝 z, dist (r t x) (r z x) < ε ∧
      ∀ a : ℝ, 0 < a → a ≤ d →
        dist ((p t a).sp x) ((p t a).sp (r t x)) / a < ε + ε := by
  have ht : Tendsto (fun d => dist ((p z d).sp x) ((p z d).sp (r z x)) / d)
      (𝓝[>] 0) (𝓝 0) := (h.atPt z).matches' x
  obtain ⟨d,hd,hd'⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds he))).exists
  refine ⟨d,hd,?_⟩
  filter_upwards [((h.cont d x (r z x)).div_const d).continuousAt.eventually
    (gt_mem_nhds hd')] with t ht'
  change dist ((p t d).sp x) ((p t d).sp (r z x)) / d < ε at ht'
  have hh := (h.lower t x ((h.atPt z).mem x) hd).trans_lt ht'
  refine ⟨hh, fun a ha had => ?_⟩
  have g := h.atPt t
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (dist_triangle _ ((p t a).sp (r z x)) _) ha.le)
  rw [add_div]
  refine add_lt_add ((h.mono t x _ ha had).trans_lt ht') ?_
  rw [dist_comm, (g.lights _).dist_sp (g.good _) (g.mem x) ((h.atPt z).mem x),
    max_eq_left ha.le, mul_div_cancel_left₀ _ ha.ne']
  exact hh

public theorem continuous (X) :
    Continuous fun v : Ω × S.pred X => r v.1 v.2 := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨z, x⟩
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨_,_,hf⟩ := h.slot z x _ (half_pos he)
  filter_upwards [(continuous_fst.continuousAt (x := (z,x))).eventually hf,
    (continuous_snd.continuousAt (x := (z,x))).eventually (Metric.ball_mem_nhds x (half_pos he))]
    with v hv hv'
  exact (dist_triangle (r v.1 v.2) (r v.1 x) (r z x)).trans_lt
    ((add_lt_add (((h.atPt _).dist_le ..).trans_lt hv') hv.1).trans_eq (add_halves ε))

variable {K : Set Ω}

public theorem matching (hK : IsCompact K) (x : S.pred X) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] 0, ∀ z ∈ K, dist ((p z d).sp x) ((p z d).sp (r z x)) ≤ d * ε := by
  refine hK.induction_on
    (p := fun J => ∀ᶠ d in 𝓝[>] 0, ∀ z ∈ J,
      dist ((p z d).sp x) ((p z d).sp (r z x)) ≤ d * ε)
    ?_ ?_ ?_ ?_
  · exact .of_forall fun _ z hz => hz.elim
  · intro _ _ hs ih; exact ih.mono fun _ hd z hz => hd z (hs hz)
  · intro _ _ ih jh
    exact (ih.and jh).mono fun _ hd z hz => hz.elim (hd.1 z) (hd.2 z)
  · intro z _
    obtain ⟨d,hd,hz⟩ := h.slot z x _ (half_pos he)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hz, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hd] with a ha t ht
    exact (div_le_iff₀' ha.1).mp ((ht.2 a ha.1 ha.2).le.trans_eq (add_halves ε))

private theorem limit (hK : IsCompact K) (x : S.pred X) :
    Tendsto (fun z : ℝ × Ω =>
      dist ((p z.2 z.1).sp x) ((p z.2 z.1).sp (r z.2 x)) / z.1)
      ((𝓝[>] 0) ×ˢ 𝓟 K) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_prod_principal_iff.mpr ?_
  filter_upwards [h.matching hK x _ (half_pos he), self_mem_nhdsWithin] with d hd hd' z hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg (le_of_lt hd'))]
  exact ((div_le_iff₀' hd').mpr (hd z hz)).trans_lt (half_lt_self he)

public theorem short (hK : IsCompact K) {V : C → Type*} (t : PPTerm V X)
    (x : ∀ {Y}, V Y → S.pred Y) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] 0, ∀ z ∈ K,
      |rk (t.eval (fun i => (p z d).sp (x i))) / d -
        rk (t.eval (fun i => r z (x i)))| ≤ ε := by
  have hc : Tendsto (fun z : ℝ × Ω => t.cost (fun i =>
      dist ((p z.2 z.1).sp (x i)) ((p z.2 z.1).sp (r z.2 (x i))) / z.1))
      ((𝓝[>] 0) ×ˢ 𝓟 K) (𝓝 0) := by
    conv_rhs => rw [← t.cost_zero]
    exact t.tendsto_cost (fun _ i => h.limit hK (x i))
  have hc' := eventually_prod_principal_iff.mp (hc.eventually (gt_mem_nhds he))
  filter_upwards [hc', self_mem_nhdsWithin] with d hc hd z hz
  have hcost := hc z hz
  change 0 < d at hd
  have g := h.atPt z
  let v := t.eval (fun i => r z (x i))
  have e : rk v = rk ((p z d).sp v) / d := by
    rw [(g.good d).rk_sp, max_eq_left hd.le, mul_div_cancel_left₀ _ hd.ne']
  dsimp only [v] at e
  rw [e, ← sub_div, abs_div, abs_of_pos hd,
    ((g.lights d).term (g.good d) t (fun i => r z (x i)) (fun _ _ => g.mem _)).2]
  change t.cost (fun i => dist ((p z d).sp (x i)) ((p z d).sp (r z (x i))) / d) < ε at hcost
  rw [t.cost_post (· / d) (zero_div _) (fun _ _ => add_div ..)] at hcost
  simp only [(p z d).dist_eq] at hcost
  refine le_trans (div_le_div_of_nonneg_right
    ((abs_rk_sub_le_rdist ..).trans ?_) hd.le) hcost.le
  change dist (_ : (p z d).pred X) _ ≤ _
  rw [(p z d).dist_eq]
  exact (p z d).mono.dist_eval ..

end Tangents
end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

module

public import OAI.NumberTheory.Langlands.Panel.Session
import OAI.NumberTheory.Langlands.Score2.Thin
import OAI.NumberTheory.Langlands.ScoreLift
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.RankLimit.ScoreLimitMoment
import OAI.NumberTheory.Langlands.RankLimit.ScoreTightLimit
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepClosed
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepOps

/-! Strong score representatives in a cut sequence; thinness criterion. -/

public section
noncomputable section

open Filter Topology
namespace OAI.NumberTheory.Langlands

variable {τ : Type*} {U : UFrame τ} (X : CutSeq U)
variable {x y : ∀ i, Score2 (X.L i)} {F G : Score2 X.lat}

theorem CutSeq.limit_of_thin {A : ℝ} (h : ∀ᶠ i in U.f, (x i).Thin A) :
    ∃ F, X.lim.Rep x F := by
  apply X.lim.exists_rep_of_tight
  intro ε hε
  let C := (A^2 + 1) / ε
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, ?_⟩
  filter_upwards [h] with i hi
  refine ⟨(x i).cap C, Score2.range_cap hC.le _, ?_⟩
  rw [Pi.one_apply, Real.sqrt_one, one_mul]
  refine (hi.cap hC).trans_lt ((div_lt_iff₀ hC).mpr ?_)
  rw [mul_comm, show C * ε = _ from div_mul_cancel₀ _ hε.ne']
  linarith

/-- To show a closed property of tight flags it's enough to consider flags
with strong representatives. -/
theorem CutSeq.induction_rep {p : Score2 X.lat → Prop} (hc : IsClosed {z | p z})
    (h : ∀ z F, X.lim.Rep z F → p F) (F : Score2 X.lat) : p F := by
  apply hc.mem_of_tendsto F.tendsto_clip_symm
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  obtain ⟨z,hz,hb⟩ := X.lim.lift_bounded X.lim_surjective (neg_le_self ht)
    (Score2.range_cap ht F)
  apply h (fun i => ⟨z i,(hb i).bounded.l2⟩)
  exact hz.rep_bounded ⟨_,_,Eventually.of_forall hb⟩

variable {X}
namespace RankLimit.Rep

theorem cut_dist (hx : X.lim.Rep x F) (hy : X.lim.Rep y G) :
    Tendsto (fun i => dist (x i) (y i)) U.f (𝓝 (dist F G)) := by
  simpa only [Pi.one_apply, Real.sqrt_one, one_mul] using hx.tendsto_dist hy

theorem cut_norm (hx : X.lim.Rep x F) :
    Tendsto (fun i => dist (x i) 0) U.f (𝓝 (dist F 0)) :=
  hx.cut_dist X.lim.rep_zero

theorem cut_pair (hx : X.lim.Rep x F) (hy : X.lim.Rep y G) :
    Tendsto (fun i => pairing (x i) (y i)) U.f (𝓝 (pairing F G)) := by
  simpa only [Score2.pairing_eq, Pi.one_apply, one_mul] using hx.tendsto_pair hy

theorem cut_dilate (hx : X.lim.Rep x F) (t : ℝ) :
    X.lim.Rep (fun i => dilate t (x i)) (dilate t F) := by
  simp only [Score2.dilate_eq]
  exact hx.scale tendsto_const_nhds

theorem cut_add (hx : X.lim.Rep x F) (hy : X.lim.Rep y G) :
    X.lim.Rep (fun i => coneAdd (x i) (y i)) (coneAdd F G) := by
  simp only [Score2.coneAdd_eq]
  exact hx.add hy

theorem eq_close (hx : X.lim.Rep x F) (hy : X.lim.Rep y G)
    (h : Tendsto (fun i => dist (x i) (y i)) U.f (𝓝 0)) :
    F = G :=
  dist_eq_zero.mp (tendsto_nhds_unique (hx.cut_dist hy) h)

end RankLimit.Rep

namespace Panel

theorem tendsto_le_eta {l : Filter τ} {x y : τ → ℝ} {a : ℝ}
    (hx : Tendsto x l (𝓝 a))
    (g : ℝ → ℝ) (hg : ContinuousAt g 0) (hz : g 0 = 0)
    (h : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ i in l, |x i - y i| ≤ g η) :
    Tendsto y l (𝓝 a) := by
  apply hx.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have tg : Tendsto g (𝓝[>] 0) (𝓝 0) := hg.tendsto.mono_left nhdsWithin_le_nhds |>.mono_right (by rw [hz])
  obtain ⟨η,hη,hlt⟩ := (Eventually.and (Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1))
    (tg.eventually (gt_mem_nhds hε))).exists
  filter_upwards [h η hη.1 hη.2] with i hi
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, Real.dist_eq]
  exact hi.trans_lt hlt

end Panel
end OAI.NumberTheory.Langlands

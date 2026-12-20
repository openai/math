module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Exponential map from a local chart

For a compact abelian topological group with a differentiable group law in a
local chart, construct directly an exponential local homeomorphism. For each
tangent vector x take a cluster limit of n times the point with coordinates x/n.
The first-order estimate with small relative error per step gives that the limit
is additive, with strict derivative the identity.
-/

public section
noncomputable section

namespace SAV.Torus
open Filter Topology

/-- A local chart with the group law approximately additive. -/
structure LocalChart (G E : Type*) [AddCommGroup G] [TopologicalSpace G]
    [NormedAddCommGroup E] where
  coord : G → E
  point : E → G
  coord_zero : coord 0 = 0
  point_zero : point 0 = 0
  left : ∀ᶠ x in 𝓝 0, point (coord x) = x
  right : ∀ᶠ v in 𝓝 0, coord (point v) = v
  cont : Tendsto coord (𝓝 0) (𝓝 0)
  cont' : ∀ᶠ v in 𝓝 0, ContinuousAt point v
  error : ∀ ε : ℝ, 0 < ε → ∀ᶠ z : G × G in 𝓝 0,
    ‖coord (z.1 + z.2) - coord z.1 - coord z.2‖ ≤ ε * ‖coord z.2‖

namespace LocalChart

variable {G E : Type*} [AddCommGroup G] [TopologicalSpace G]
  [NormedAddCommGroup E] (c : LocalChart G E)

theorem point_cont : Tendsto c.point (𝓝 0) (𝓝 0) := by
  simpa [ContinuousAt, c.point_zero] using c.cont'.self_of_nhds

private theorem point_add [IsTopologicalAddGroup G] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : E × E in 𝓝 0,
      ∃ w, c.point z.1 + c.point z.2 = c.point w ∧ ‖w - z.1 - z.2‖ ≤ ε * ‖z.2‖ := by
  have h₁ : Tendsto (fun z : E × E => c.point z.1) (𝓝 0) (𝓝 0) :=
    c.point_cont.comp continuous_fst.continuousAt
  have h₂ : Tendsto (fun z : E × E => c.point z.2) (𝓝 0) (𝓝 0) :=
    c.point_cont.comp continuous_snd.continuousAt
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  filter_upwards [(h₁.prodMk_nhds h₂).eventually (c.error ε hε),
    h₃.eventually c.left,
    (continuous_fst.tendsto (0 : E × E)).eventually c.right,
    (continuous_snd.tendsto (0 : E × E)).eventually c.right]
    with z he hi hx hy
  exact ⟨_, hi.symm, by simpa only [hx, hy] using he⟩

private theorem point_nsmul [IsTopologicalAddGroup G] (ε : ℝ)
    (hε : 0 < ε) (hle : ε ≤ 1) :
    ∃ δ > (0 : ℝ), ∀ (v : E) (n : ℕ), n * ‖v‖ < δ →
      ∃ w, n • c.point v = c.point w ∧ ‖w - n • v‖ ≤ ε * (n * ‖v‖) := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (c.point_add ε hε)
  refine ⟨δ / 2, by positivity, ?_⟩
  intro v n
  induction n with
  | zero => exact fun _ => ⟨0, by simp [c.point_zero]⟩
  | succ n ih =>
    intro hn
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    have hnv : 0 ≤ n * ‖v‖ := by positivity
    obtain ⟨w,he,hw⟩ := ih (by linarith [norm_nonneg v])
    have hw' : ‖w‖ < δ := calc
      _ ≤ ‖w - n • v‖ + ‖n • v‖ := by
        simpa using norm_add_le (w - n • v) (n • v)
      _ ≤ 1 * (n * ‖v‖) + n * ‖v‖ :=
        add_le_add (hw.trans (mul_le_mul_of_nonneg_right hle hnv)) norm_nsmul_le
      _ < δ := by linarith [norm_nonneg v]
    obtain ⟨w',he',herr⟩ := h (y := (w,v)) (by
      rw [dist_zero_right, Prod.norm_def]
      exact max_lt hw' (show ‖v‖ < δ by linarith))
    refine ⟨w', by rw [succ_nsmul, he]; exact he', ?_⟩
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul, mul_add]
    rw [show w' - (n • v + v) = w - n • v + (w' - w - v) by abel]
    exact (norm_add_le _ _).trans (add_le_add hw herr)

variable [NormedSpace ℝ E]

private def tiny (x : E) (n : ℕ) : G :=
  c.point ((n : ℝ)⁻¹ • x)

private theorem tiny_input (x : E) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • x) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0)).smul_const x

private theorem tiny_tendsto (x : E) : Tendsto (c.tiny x) atTop (𝓝 0) :=
  c.point_cont.comp (tiny_input x)

private theorem nscale {n : ℕ} (hn : 0 < n) (x : E) :
    (n : ℝ) * ‖(n : ℝ)⁻¹ • x‖ = ‖x‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]

variable [IsTopologicalAddGroup G]

private theorem tiny_defect (x y : E) :
    Tendsto (fun n => n • c.tiny x n + n • c.tiny y n - n • c.tiny (x+y) n)
      atTop (𝓝 0) := by
  let z n := c.tiny x n + c.tiny y n - c.tiny (x+y) n
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa using ((c.tiny_tendsto x).add (c.tiny_tendsto y)).sub (c.tiny_tendsto (x+y))
  intro s hs
  rw [mem_map]
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (c.point_cont hs)
  obtain ⟨δ,hδ,hpow⟩ := c.point_nsmul 1 one_pos le_rfl
  let M := ‖y‖ + ‖x + y‖
  have hM : 0 < M + 1 := by unfold M; positivity
  let ε := min δ (r / 2) / (M + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε * M < min δ (r / 2) := by
    rw [← div_mul_cancel₀ (min δ (r / 2)) hM.ne']
    exact mul_lt_mul_of_pos_left (by linarith) hε
  have hc (u : E) : ∀ᶠ n in atTop, c.coord (c.tiny u n) = (n : ℝ)⁻¹ • u :=
    (tiny_input u).eventually c.right
  filter_upwards [((c.tiny_tendsto x).prodMk_nhds (c.tiny_tendsto y)).eventually (c.error ε hε),
    (hz.prodMk_nhds (c.tiny_tendsto (x+y))).eventually (c.error ε hε),
    hc x, hc y, hc (x+y), hz.eventually c.left, eventually_gt_atTop 0]
    with n he he' hx hy hxy hi hn
  rw [hx, hy] at he
  rw [show z n + c.tiny (x+y) n = c.tiny x n + c.tiny y n from sub_add_cancel _ _,
    hxy] at he'
  have hez : ‖c.coord (z n)‖ ≤ ε * ‖(n : ℝ)⁻¹ • y‖ + ε * ‖(n : ℝ)⁻¹ • (x+y)‖ := by
    refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_sub_le _ _).trans (add_le_add he he'))
    rw [smul_add]
    abel
  have hsmall : n * ‖c.coord (z n)‖ < min δ (r / 2) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hez (Nat.cast_nonneg n))
    rw [← mul_add, mul_left_comm, mul_add (n : ℝ), nscale hn, nscale hn]
    exact hε'
  obtain ⟨w,hw,hwn⟩ := hpow _ n (lt_min_iff.mp hsmall).1
  change n • c.tiny x n + n • c.tiny y n - n • c.tiny (x+y) n ∈ s
  rw [hi] at hw
  rw [← smul_add, ← smul_sub, hw]
  apply hr'
  rw [Metric.mem_ball, dist_zero_right]
  calc
    ‖w‖ ≤ ‖w - n • c.coord (z n)‖ + ‖n • c.coord (z n)‖ := by
      simpa using norm_add_le (w - n • c.coord (z n)) (n • c.coord (z n))
    _ < r := by
      linarith [(lt_min_iff.mp hsmall).2, norm_nsmul_le (a := c.coord (z n)) (n := n)]

private def uf : Ultrafilter ℕ := Ultrafilter.of atTop

private def expRaw (x : E) : G :=
  (uf.map (fun n => n • c.tiny x n)).lim

variable [CompactSpace G]

omit [IsTopologicalAddGroup G] in
private theorem converges (x : E) :
    Tendsto (fun n => n • c.tiny x n) uf (𝓝 (c.expRaw x)) :=
  Ultrafilter.le_nhds_lim (uf.map _)

variable [T2Space G]

private theorem expRaw_add (x y : E) :
    c.expRaw (x + y) = c.expRaw x + c.expRaw y := by
  symm
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (((c.converges x).add (c.converges y)).sub (c.converges (x+y)))
  exact (c.tiny_defect x y).mono_left (Ultrafilter.of_le _)

/-- Exponential from the local chart. -/
def exp : E →+ G where
  toFun := c.expRaw
  map_add' := c.expRaw_add
  map_zero' := by simpa using (c.expRaw_add 0 0).symm

variable [ProperSpace E]

private theorem exp_estimate (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ x in 𝓝 0, c.point (c.coord (c.exp x)) = c.exp x ∧
      ‖c.coord (c.exp x) - x‖ ≤ ε * ‖x‖ := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (c.cont'.and c.right)
  obtain ⟨δ,hδ,hpow⟩ := c.point_nsmul ε hε hε'
  refine Metric.eventually_nhds_iff.mpr ⟨min δ (r/2), by positivity, ?_⟩
  intro x hx
  rw [dist_zero_right, lt_min_iff] at hx
  let B := Metric.closedBall x (ε * ‖x‖)
  have hB (w) (hw : w ∈ B) : dist w 0 < r := by
    have hw' : dist w x ≤ ε * ‖x‖ := hw
    apply (dist_triangle w x 0).trans_lt
    rw [dist_zero_right]
    linarith [mul_le_mul_of_nonneg_right hε' (norm_nonneg x)]
  have him : IsClosed (c.point '' B) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (show ContinuousOn c.point B from
        fun w hw => (hr' (hB w hw)).1.continuousWithinAt)).isClosed
  have hm : c.exp x ∈ c.point '' B := by
    apply him.mem_of_tendsto (c.converges x)
    refine Filter.Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨w,ew,hw⟩ := hpow ((n : ℝ)⁻¹ • x) n (by rw [nscale hn]; exact hx.1)
    refine ⟨w, ?_, ew.symm⟩
    rw [nscale hn, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_smul] at hw
    exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hw)
  obtain ⟨w,hw,ew⟩ := hm
  rw [← ew, (hr' (hB w hw)).2]
  exact ⟨rfl, by rw [← dist_eq_norm]; exact hw⟩

theorem exp_error (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 0, ‖c.coord (c.exp x) - x‖ ≤ ε * ‖x‖ := by
  filter_upwards [c.exp_estimate (min ε 1) (by positivity) (min_le_right _ _)]
    with x h
  exact h.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))

theorem exp_coord_bound :
    ∀ᶠ x in 𝓝 0, ‖c.coord (c.exp x)‖ ≤ 2 * ‖x‖ := by
  filter_upwards [c.exp_error 1 one_pos] with x h
  have := norm_add_le (c.coord (c.exp x) - x) x
  rw [sub_add_cancel] at this
  linarith

theorem exp_coord_bound' :
    ∀ᶠ x in 𝓝 0, ‖x‖ ≤ 2 * ‖c.coord (c.exp x)‖ := by
  filter_upwards [c.exp_error (1/2) (by norm_num)] with x h
  have := norm_sub_le (c.coord (c.exp x)) (c.coord (c.exp x) - x)
  rw [sub_sub_cancel] at this
  linarith

theorem exp_cont : Tendsto c.exp (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun x => c.coord (c.exp x)) (𝓝 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [c.exp_coord_bound, Metric.ball_mem_nhds 0 (show 0 < ε/2 by positivity)]
      with x hx hx'
    rw [Metric.mem_ball, dist_zero_right] at hx'
    rw [dist_zero_right]
    linarith
  refine (c.point_cont.comp h).congr' ?_
  filter_upwards [c.exp_estimate 1 one_pos le_rfl] with x hx using hx.1

theorem exp_strict :
    HasStrictFDerivAt (fun x => c.coord (c.exp x)) (ContinuousLinearMap.id ℝ E) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hy : Tendsto (fun z : E × E => z.2) (𝓝 (0,0)) (𝓝 0) := continuous_snd.continuousAt
  have hd : Tendsto (fun z : E × E => z.1 - z.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa using! (continuous_fst.sub continuous_snd).tendsto ((0,0) : E × E)
  have hp : Tendsto (fun z : E × E => (c.exp z.2, c.exp (z.1 - z.2))) (𝓝 (0,0)) (𝓝 0) :=
    (c.exp_cont.comp hy).prodMk_nhds (c.exp_cont.comp hd)
  have hε' : 0 < ε/3 := by positivity
  filter_upwards [hp.eventually (c.error _ hε'),
    hd.eventually (c.exp_error _ hε'), hd.eventually c.exp_coord_bound]
    with z he hd hb
  rw [← map_add, add_sub_cancel] at he
  apply (norm_sub_le_norm_sub_add_norm_sub _ (c.coord (c.exp (z.1-z.2))) _).trans
  calc
    _ ≤ ε/3 * (2 * ‖z.1-z.2‖) + ε/3 * ‖z.1-z.2‖ :=
      add_le_add (he.trans (mul_le_mul_of_nonneg_left hb hε'.le)) hd
    _ = _ := by ring

theorem map_exp_nhds : map c.exp (𝓝 0) = 𝓝 0 := by
  have hcoord : map (c.coord ∘ c.exp) (𝓝 0) = 𝓝 0 := by
    simpa [c.coord_zero, Function.comp_def] using c.exp_strict.map_nhds_eq_of_surj (by simp)
  have h : map c.exp (𝓝 0) = map c.point (𝓝 0) := calc
    _ = map (c.point ∘ c.coord ∘ c.exp) (𝓝 0) :=
      by
        symm
        apply Filter.map_congr
        filter_upwards [c.exp_cont.eventually c.left] with x hx using hx
    _ = _ := by rw [← map_map, hcoord]
  rw [h]
  refine le_antisymm c.point_cont ?_
  calc
    _ = map (c.point ∘ c.coord) (𝓝 0) := by
      simpa using (map_congr (show c.point ∘ c.coord =ᶠ[𝓝 0] id from c.left)).symm
    _ ≤ _ := by rw [← map_map]; exact map_mono c.cont

theorem exp_continuous : Continuous c.exp :=
  continuous_of_continuousAt_zero c.exp (by rw [ContinuousAt, map_zero]; exact c.exp_cont)

theorem exp_open : IsOpenMap c.exp :=
  IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr c.map_exp_nhds.ge

theorem exp_discrete : DiscreteTopology c.exp.ker := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  rw [isOpen_iff_mem_nhds]
  rintro _ rfl
  have ht : Tendsto (Subtype.val : c.exp.ker → E) (𝓝 0) (𝓝 0) := continuous_subtype_val.continuousAt
  filter_upwards [ht.eventually c.exp_coord_bound'] with x hx
  have hx0 : c.exp x.val = 0 := x.property
  rw [hx0, c.coord_zero, norm_zero, mul_zero, norm_le_zero_iff] at hx
  exact Set.mem_singleton_iff.mpr (Subtype.ext hx)

end LocalChart
end SAV.Torus

import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
import Mathlib.Topology.IsLocalHomeomorph

/-!
Brown's open-cell theorem identifies a σ-compact Hausdorff space with Euclidean space if every
compact subset lies in an open Euclidean cell. Radial compression gives an exhaustion by compatible
charts.
-/

/-! Radial compression with support control. -/

namespace OAI.Topology.OpenCell

noncomputable section

open Filter Set Function _root_.Topology
section Tent
variable (a b c d : ℝ)

private def tent (x : ℝ) : ℝ := min x (max (a + (b-a)/(c-a)*(x-a)) (d + (d-b)/(d-c)*(x-d)))

variable {a b c d} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
include hab hbc hcd
private theorem strictMono_tent : StrictMono (tent a b c d) := by
  intro x y hxy
  apply lt_min
  · exact lt_of_le_of_lt (min_le_left _ _) hxy
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  have h₁ : 0 < (b-a)/(c-a) := div_pos (sub_pos.mpr hab) (sub_pos.mpr (lt_of_lt_of_le hab hbc))
  have h₂ : 0 < (d-b)/(d-c) := div_pos (sub_pos.mpr (lt_of_le_of_lt hbc hcd)) (sub_pos.mpr hcd)
  apply max_lt
  · exact lt_of_lt_of_le (show a+_ < a+(b-a)/(c-a)*(y-a) by gcongr) (le_max_left _ _)
  · exact lt_of_lt_of_le (show d+_ < d+(d-b)/(d-c)*(y-d) by gcongr) (le_max_right _ _)

omit hcd in
private theorem tent_lo {x : ℝ} (hx : x ≤ a) : tent a b c d x = x := by
  have hac := lt_of_lt_of_le hab hbc
  have h : (b-a)/(c-a) ≤ 1 := (div_le_one (sub_pos.mpr hac)).2 (by linarith)
  apply min_eq_left
  apply le_trans _ (le_max_left _ _)
  nlinarith

omit hab in
private theorem tent_hi {x : ℝ} (hx : d ≤ x) : tent a b c d x = x := by
  have h : 1 ≤ (d-b)/(d-c) := (one_le_div (sub_pos.mpr hcd)).2 (by linarith)
  apply min_eq_left
  apply le_trans _ (le_max_right _ _)
  nlinarith

private theorem tent_at : tent a b c d c = b := by
  have ha : c - a ≠ 0 := (sub_pos.mpr (lt_of_lt_of_le hab hbc)).ne'
  have hd : d - c ≠ 0 := (sub_pos.mpr hcd).ne'
  have h : c - d = -(d-c) := neg_sub .. |>.symm
  rw [tent, h, mul_neg, div_mul_cancel₀ _ hd, div_mul_cancel₀ _ ha,
    ← sub_eq_add_neg, sub_sub_cancel, add_sub_cancel, max_self, min_eq_right hbc]

private theorem surjective_tent : Surjective (tent a b c d) := by
  apply Continuous.surjective (f := tent a b c d)
  · unfold tent; fun_prop
  · apply tendsto_id.congr'
    filter_upwards [eventually_ge_atTop d] with x hx using (tent_hi hbc hcd hx).symm
  · apply tendsto_id.congr'
    filter_upwards [eventually_le_atBot a] with x hx using (tent_lo hab hbc hx).symm

private noncomputable def tentIso :=
  StrictMono.orderIsoOfSurjective (tent a b c d) (strictMono_tent hab hbc hcd)
    (surjective_tent hab hbc hcd)

end Tent
section Rad
variable {f : ℝ ≃o ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def radialMap (f : ℝ ≃o ℝ) (x : E) := (f ‖x‖ / ‖x‖) • x

variable (h : f 0 = 0)
include h
private lemma norm_radialMap (x : E) : ‖radialMap f x‖ = f ‖x‖ := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp [radialMap, h]
  rw [radialMap, norm_smul, Real.norm_eq_abs, abs_of_nonneg, div_mul_cancel₀ _
      (norm_ne_zero_iff.mpr hx)]
  exact div_nonneg (h ▸ f.monotone (norm_nonneg x)) (norm_nonneg _)

private theorem radialMap_leftInverse : LeftInverse (radialMap f.symm : E → E) (radialMap f) := by
  intro x
  rcases eq_or_ne x 0 with rfl|hx
  · simp [radialMap]
  have hx₀ := norm_pos_iff.mpr hx
  have h₁ : 0 < f ‖x‖ := h ▸ f.strictMono hx₀
  rw [radialMap, norm_radialMap h, OrderIso.symm_apply_apply, radialMap, smul_smul]
  rw [show _ / _ * _ = (1 : ℝ) by field_simp, one_smul]

omit h in
private lemma radialMap_of_norm_le {a : ℝ} (ha : ∀ x ≤ a, f x = x) {x : E} (hx : ‖x‖ ≤ a) :
    radialMap f x = x := by
  rcases eq_or_ne x 0 with rfl|hx'
  · simp [radialMap]
  · rw [radialMap, ha _ hx, div_self (norm_ne_zero_iff.mpr hx'), one_smul]

omit h in
private theorem continuous_radialMap {a : ℝ} (ha : 0 < a) (hf : ∀ x ≤ a, f x = x) :
    Continuous (radialMap (E := E) f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl|hx
  · apply (continuousAt_id (x := (0 : E))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : E) ha] with y hy
    apply radialMap_of_norm_le hf; simp at hy; exact hy.le
  · unfold radialMap
    fun_prop (disch := simp_all)

end Rad

/-- Compress the `R`-ball into the `r`-ball, stationary inside `a` and outside `d`. -/
theorem exists_radial_compress (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a r R d : ℝ} (ha : 0 < a) (har : a < r) (hrR : r ≤ R) (hRd : R < d) :
    ∃ H : E ≃ₜ E, (∀ x : E, ‖x‖ ≤ a → H x = x) ∧
      (∀ x : E, d ≤ ‖x‖ → H x = x) ∧
        MapsTo H (Metric.closedBall 0 R) (Metric.closedBall 0 r) := by
  let f := tentIso har hrR hRd
  have hlo : ∀ x ≤ a, f x = x := fun _ hx => tent_lo har hrR hx
  have hsym : ∀ x ≤ a, f.symm x = x := fun x hx => f.symm_apply_eq.mpr (hlo x hx).symm
  let F : E ≃ₜ E := {
    toFun := radialMap f
    invFun := radialMap f.symm
    left_inv := radialMap_leftInverse (hlo 0 ha.le)
    right_inv := radialMap_leftInverse (hsym 0 ha.le)
    continuous_toFun := continuous_radialMap ha hlo
    continuous_invFun := continuous_radialMap ha hsym }
  refine ⟨F, fun x hx => radialMap_of_norm_le hlo hx, ?_, ?_⟩
  · intro x hx
    change radialMap f x = x
    have hnx := lt_of_le_of_lt' hx (lt_trans ha (lt_trans (lt_of_lt_of_le har hrR) hRd))
    rw [radialMap, show f ‖x‖ = ‖x‖ from tent_hi hrR hRd hx, div_self hnx.ne', one_smul]
  · intro x hx
    simp at hx ⊢
    change ‖radialMap f x‖ ≤ r
    rw [norm_radialMap (hlo 0 ha.le)]
    exact le_trans (f.monotone hx) (le_of_eq (tent_at har hrR hRd))

end

end OAI.Topology.OpenCell

namespace OAI.Topology.OpenCell

noncomputable section

open Filter Set Function _root_.Topology Metric Bornology
section Extend
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
variable {e : E → X}

open Classical in
private def push (e : E → X) (F : E ≃ₜ E) (x : X) : X :=
  if h : x ∈ range e then e (F h.choose) else x

omit [TopologicalSpace X] [T2Space X] in
private theorem push_apply (hi : Injective e) (F : E ≃ₜ E) (x : E) : push e F (e x) = e (F x) := by
  have h : e x ∈ range e := mem_range_self _
  rw [push, dite_eq_left h, hi h.choose_spec]

omit [TopologicalSpace X] [T2Space X] in
private theorem push_of_notMem_range {x : X} (hx : x ∉ range e) (F : E ≃ₜ E) : push e F x = x :=
  dite_eq_right hx

omit [TopologicalSpace X] [T2Space X] in
private theorem push_leftInverse (hi : Injective e) (F : E ≃ₜ E) :
    LeftInverse (push e F.symm) (push e F) := by
  intro x
  by_cases hx : x ∈ range e
  · obtain ⟨x, rfl⟩ := hx; rw [push_apply hi, push_apply hi]; simp
  · rw [push_of_notMem_range hx, push_of_notMem_range hx]

omit [TopologicalSpace X] [T2Space X] in
private theorem push_of_notMem_image {K : Set E} {F : E ≃ₜ E} (hi : Injective e)
    (h : ∀ x, x ∉ K → F x = x) {x : X} (hx : x ∉ e '' K) : push e F x = x := by
  by_cases hy : x ∈ range e
  · obtain ⟨x, rfl⟩ := hy; rw [push_apply hi, h x fun hk => hx (mem_image_of_mem e hk)]
  · exact push_of_notMem_range hy _

private theorem continuous_push {K : Set E} {F : E ≃ₜ E} (he : IsOpenEmbedding e)
    (hK : IsCompact K) (h : ∀ x, x ∉ K → F x = x) : Continuous (push e F) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ range e
  · obtain ⟨x, rfl⟩ := hx
    unfold ContinuousAt Tendsto
    rw [← he.map_nhds_eq, map_map, push_apply he.injective]
    have eq : push e F ∘ e = e ∘ F := funext (push_apply he.injective F)
    rw [eq]
    exact (he.continuous.comp F.continuous).continuousAt
  · apply continuousAt_id.congr_of_eventuallyEq
    have nx : x ∉ e '' K := fun h => hx (image_subset_range _ _ h)
    filter_upwards [(hK.image he.continuous).isClosed.isOpen_compl.mem_nhds nx] with y hy
    exact push_of_notMem_image he.injective h hy

theorem extends_of_compact_support {K : Set E} {F : E ≃ₜ E} (he : IsOpenEmbedding e)
    (hK : IsCompact K) (h : ∀ x, x ∉ K → F x = x) :
    ∃ H : X ≃ₜ X, H ∘ e = e ∘ F ∧ ∀ x : X, x ∉ e '' K → H x = x := by
  exact ⟨ {
    toFun := push e F
    invFun := push e F.symm
    left_inv := push_leftInverse he.injective _
    right_inv := push_leftInverse he.injective _
    continuous_toFun := continuous_push he hK h
    continuous_invFun := continuous_push he hK (fun x hx => F.symm_apply_eq.mpr (h x hx).symm) },
    funext (push_apply he.injective F), fun _ hx => push_of_notMem_image he.injective h hx⟩

end Extend

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X] {e f : E → X}

omit [T2Space X] in
private lemma symm_eqOn_id {H : X ≃ₜ X} {s : Set X} (h : EqOn H _root_.id sᶜ) :
    EqOn H.symm _root_.id sᶜ := fun _y hy => H.symm_apply_eq.mpr (h hy).symm

omit [T2Space X] in
private lemma preserves_of_supported {H : X ≃ₜ X} {s : Set X} (h : EqOn H _root_.id sᶜ) :
    MapsTo H s s := by
  intro x hx
  by_contra hy
  exact hy ((H.injective (show H (H x) = H x from h hy)).symm ▸ hx)
/-- Compress a compact set in a chart while fixing a small ball and everything off the chart. -/
theorem chart_compress (he : IsOpenEmbedding e) {K : Set X}
    (hk : IsCompact K) (hke : K ⊆ range e) {a r : ℝ} (ha : 0 < a) (har : a < r) :
    ∃ H : X ≃ₜ X, MapsTo H K (e '' closedBall 0 r) ∧ EqOn H id (e '' closedBall 0 a)
      ∧ EqOn H id (range e)ᶜ := by
  have hpre : IsCompact (e ⁻¹' K) := he.toIsEmbedding.isCompact_iff.mpr (by
    rwa [image_preimage_eq_of_subset hke])
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 hpre.isBounded
  obtain ⟨F, Fa, Fd, Fcomp⟩ := exists_radial_compress E ha har (le_max_left r R)
    (lt_add_one (max r R))
  obtain ⟨H, heq, hoff⟩ := extends_of_compact_support (K := closedBall 0 (max r R + 1)) he
    (isCompact_closedBall ..) (fun x hx => Fd x (by simp at hx; exact hx.le))
  refine ⟨H, ?_, ?_, fun x hx => hoff x fun h => hx (image_subset_range _ _ h)⟩
  · intro x hx
    obtain ⟨x, rfl⟩ := hke hx
    exact ⟨F x, Fcomp (closedBall_subset_closedBall (le_max_right r R) (hR hx)),
        (congr_fun heq x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    change H (e x) = e x
    simpa [Fa x (by simpa using hx)] using (show H (e x) = e (F x) from congrFun heq x)

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space X] in
private theorem recenter (x : X) (h : x ∈ range f) (hf : IsOpenEmbedding f) :
    ∃ g : E → X, g 0 = x ∧ IsOpenEmbedding g ∧ range g = range f := by
  obtain ⟨x, rfl⟩ := h
  let H := Homeomorph.addRight x
  refine ⟨f ∘ H, by simp [H], hf.comp H.isOpenEmbedding, ?_⟩
  rw [range_comp, H.surjective.range_eq, image_univ]

theorem engulf (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f) (hef : range e ⊆ range f)
    {K L : Set X} (hk : IsCompact K) (hK : K ⊆ range e) (hl : IsCompact L)
    (hL : L ⊆ range f) :
    ∃ H : X ≃ₜ X, MapsTo H L (range e) ∧ EqOn H id K ∧ EqOn H id (range f)ᶜ := by
  obtain ⟨g, hg0, hg, hgf⟩ := recenter _ (hef (mem_range_self 0)) hf
  rw [← hgf] at hef hL ⊢
  have mem : g ⁻¹' range e ∈ 𝓝 0 := hg.continuous.continuousAt.preimage_mem_nhds
    (he.isOpen_range.mem_nhds (hg0.symm ▸ mem_range_self 0))
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp mem
  obtain ⟨b, hb, hbr⟩ := exists_between hr
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have mem : e ⁻¹' (g '' closedBall 0 a) ∈ 𝓝 0 := he.continuous.continuousAt.preimage_mem_nhds
    (hg0 ▸ (hg.image_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 ha)))
  obtain ⟨w, hw, hwb⟩ := Metric.mem_nhds_iff.mp mem
  obtain ⟨z, hz, hzw⟩ := exists_between hw
  obtain ⟨y, hy, hyz⟩ := exists_between hz
  obtain ⟨D, hDK, _, hDi⟩ := chart_compress he hk hK hy hyz
  have hDg : EqOn D id (range g)ᶜ := hDi.mono (compl_subset_compl.mpr hef)
  obtain ⟨G, hGL, hGK, hGi⟩ := chart_compress hg (hl.image D.continuous)
    (image_subset_iff.mpr ((preserves_of_supported hDg).mono_left hL)) ha hab
  refine ⟨(D.trans G).trans D.symm, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, h⟩ := hGL (mem_image_of_mem D hx)
    change D.symm (G (D x)) ∈ _
    rw [← h]
    exact preserves_of_supported (symm_eqOn_id hDi)
      (hr' (closedBall_subset_ball hbr hy))
  · intro x hx
    change D.symm (G (D x)) = x
    have : D x ∈ g '' closedBall 0 a := by
      obtain ⟨z, hz, rfl'⟩ := hDK hx
      rw [← rfl']
      exact hwb (closedBall_subset_ball hzw hz)
    rw [hGK this]; simp
  · intro x hx
    change D.symm (G (D x)) = _
    rw [hDg hx]
    change D.symm (G x) = _
    rw [hGi hx]
    exact symm_eqOn_id hDg hx

end

end OAI.Topology.OpenCell

namespace OAI.Topology.OpenCell

open Set Filter _root_.Topology Function Metric
variable {E X : Type*} [MetricSpace E] [Zero E] [TopologicalSpace X]

/-- Given a series of charts stable on successively larger balls and covering `X` on those
balls, `X` is a topological disk. -/
theorem nonempty_homeomorph_of_compatible_exhaustion (f : ℕ → E → X)
    (hf : ∀ n, IsOpenEmbedding (f n))
    (r : ℕ → ℝ) (u : Monotone r) (t : Tendsto r atTop atTop)
    (s : ∀ n, EqOn (f n) (f (n+1)) (ball 0 (r n)))
    (cover : (⋃ n, (f n) '' ball 0 (r n)) = univ) :
    Nonempty (X ≃ₜ E) := by
  have someBall (x : E) : ∃ n, x ∈ ball (0 : E) (r n) :=
    (t.eventually (eventually_gt_atTop (dist x 0))).exists
  choose N hN using someBall
  let F x := f (N x) x
  have stable {x : E} {i j : ℕ} (hij : i ≤ j) (hi : x ∈ ball 0 (r i)) :
      f i x = f j x := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact ih.trans (s j ((ball_subset_ball (u hj)) hi))
  have val (n : ℕ) : EqOn F (f n) (ball 0 (r n)) := fun x hx ↦
    (stable (le_max_left (N x) n) (hN x)).trans ((stable (le_max_right _ _) hx).symm)
  have bij : Bijective F := by
    constructor
    · intro x y h
      apply (hf (max (N x) (N y))).injective
      rw [← val _ (ball_subset_ball (u (le_max_right _ _)) (hN y)), ← val _
        (ball_subset_ball (u (le_max_left _ _)) (hN x))]
      exact h
    · intro x
      obtain ⟨n, v, hv, rfl⟩ := mem_iUnion.mp (show x ∈ ⋃ n, _ from cover ▸ mem_univ _)
      exact ⟨v, val _ hv⟩
  have nh (x : E) : (𝓝 x).map F = 𝓝 (F x) := by
    have e : F =ᶠ[𝓝 x] f (N x) := Filter.mem_of_superset (isOpen_ball.mem_nhds (hN x))
      fun y hy ↦ val _ hy
    rw [map_congr e, IsLocalHomeomorph.map_nhds_eq (hf _).isLocalHomeomorph x, val _ (hN x)]
  exact ⟨((Equiv.ofBijective F bij).toHomeomorphOfContinuousOpen
    (continuous_iff_continuousAt.mpr (fun x ↦ (nh x).le))
      (IsOpenMap.of_nhds_le (fun x ↦ (nh x).ge))).symm⟩

end OAI.Topology.OpenCell

namespace OAI.Topology.OpenCell

noncomputable section

open Set Function Metric _root_.Topology Filter
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X]

omit [ProperSpace E] [T2Space X] in
private theorem exists_chart_image_ball {f : E → X} (hf : IsOpenEmbedding f) {r : ℝ} (hr : 0 < r) :
    ∃ b : E → X, IsOpenEmbedding b ∧ range b = f '' ball 0 r := by
  let H : E ≃ₜ ball (0 : E) r := Homeomorph.unitBall.trans
    ((OpenPartialHomeomorph.unitBallBall (0 : E) r hr).toHomeomorphSourceTarget)
  let i : ball (0 : E) r → E := Subtype.val
  refine ⟨f ∘ i ∘ H, hf.comp ((isOpen_ball.isOpenEmbedding_subtypeVal).comp H.isOpenEmbedding), ?_⟩
  rw [range_comp, range_comp, H.surjective.range_eq, image_univ, show range i =
      _ from Subtype.range_coe]

private theorem enlarge_chart
    (h : ∀ K : Set X, IsCompact K → ∃ f : E → X, IsOpenEmbedding f ∧ K ⊆ range f)
    {f : E → X} (hf : IsOpenEmbedding f) {r : ℝ} (hr : 0 < r) (b : ℝ)
    {K : Set X} (hK : IsCompact K) :
    ∃ (f' : E → X) (r' : ℝ), IsOpenEmbedding f' ∧ r < r' ∧ b < r' ∧
      EqOn f f' (closedBall 0 r) ∧ K ⊆ f' '' ball 0 r' := by
  let B : Set X := f '' closedBall 0 r
  have hB : IsCompact B := (isCompact_closedBall ..).image hf.continuous
  obtain ⟨c, hc, c_range⟩ :=
    exists_chart_image_ball hf (zero_lt_one.trans_le (by linarith : 1 ≤ r + 1))
  obtain ⟨g, hg, hgK⟩ := h (K ∪ f '' closedBall 0 (r+1))
    (hK.union ((isCompact_closedBall ..).image hf.continuous))
  obtain ⟨F,Fcomp,FF,-⟩ := engulf hc hg (by rw [c_range]; exact
        (image_mono ball_subset_closedBall).trans (subset_union_right.trans hgK)) hB
      (by rw [c_range]; exact image_mono (closedBall_subset_ball (lt_add_one r))) hK
      (subset_union_left.trans hgK)
  let f' := F.symm ∘ f
  have hf' : IsOpenEmbedding f' := F.symm.isOpenEmbedding.comp hf
  have sub : K ⊆ range f' := by
    intro x hx
    obtain ⟨y, -, hy⟩ := (c_range ▸ Fcomp hx : F x ∈ f '' ball 0 (r+1))
    exact ⟨y, F.symm_apply_eq.mpr hy⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 <|
    (hf'.toIsEmbedding.isCompact_iff.mpr (by rwa [image_preimage_eq_of_subset sub])).isBounded
  refine ⟨f', max (max r b) R + 1, hf', (le_max_left .. |>.trans (le_max_left ..)
    ).trans_lt (lt_add_one _), (le_max_right .. |>.trans (le_max_left ..)
    ).trans_lt (lt_add_one _), fun x hx => (F.symm_apply_eq.mpr
        (FF (x := f x) (mem_image_of_mem f hx)).symm).symm, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := sub hx
  exact mem_image_of_mem f' (closedBall_subset_ball ((le_max_right ..).trans_lt (lt_add_one _))
      (hR hx))

/-- If every compact lies in the range of an open embedding `E → X`, then `X` is homeomorphic to
`E`. -/
theorem nonempty_homeomorph_of_engulfing [SigmaCompactSpace X]
    (h : ∀ K : Set X, IsCompact K → ∃ f : E → X, IsOpenEmbedding f ∧ K ⊆ range f) :
    Nonempty (X ≃ₜ E) := by
  obtain ⟨f, hf, _⟩ := h ∅ isCompact_empty

  let S := {p : (E → X) × ℝ // IsOpenEmbedding p.1 ∧ 0 < p.2}
  have rel (n : ℕ) (p : S) : ∃ q : S, p.val.2 < q.val.2 ∧ (n+1 : ℕ) < q.val.2 ∧
      EqOn p.val.1 q.val.1 (ball 0 p.val.2) ∧ compactCovering X n ⊆ q.val.1 '' ball 0 q.val.2 := by
    obtain ⟨g, r, hg, hr, hnr, hstable, hcover⟩ := enlarge_chart h p.2.1 p.2.2 ((n+1 : ℕ) : ℝ)
      (isCompact_compactCovering X n)
    exact ⟨⟨(g, r), hg, p.2.2.trans hr⟩, hr, hnr, hstable.mono ball_subset_closedBall, hcover⟩
  choose Q Qlt Qbound Qstable Qcover using rel
  let U : ℕ → S := Nat.rec ⟨(f, 1), hf, zero_lt_one⟩ Q
  refine nonempty_homeomorph_of_compatible_exhaustion (fun n => (U n).val.1) (fun n => (U n).2.1)
    (fun n => (U n).val.2)
    (monotone_nat_of_le_succ (fun n => (Qlt n (U n)).le)) ?_ (fun n => Qstable n (U n)) ?_
  · refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    cases n with
    | zero => simpa using (U 0).2.2.le
    | succ n => exact (Qbound n (U n)).le
  · apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, compactCovering X n from
      (iUnion_compactCovering X).symm ▸ mem_univ _)
    exact ⟨n+1, Qcover n (U n) hn⟩

end

end OAI.Topology.OpenCell

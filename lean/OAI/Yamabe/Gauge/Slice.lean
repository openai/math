module

public import OAI.Yamabe.Gauge.ActionDifferential
import OAI.Yamabe.Manifolds.ImplicitFunction
import OAI.Yamabe.Manifolds.Lie.Basic
import OAI.Yamabe.Gauge.PairIndex

namespace OAI

/-!
# Slices for the affine gauge action

At a free configuration we construct a slice with prescribed projection onto the
infinitesimal orbit. The implicit function theorem gives a local gauge. Properness
and freeness give local equivariance even for gauge transformations not initially
assumed small. Thus the gauge glues on an invariant open neighborhood.
-/

public section
noncomputable section
open Yamabe.Manifolds Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Gauge.AffineAction

variable {G E : Type*} [Group G] [TopologicalSpace G] [Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LieGroup G]
variable {a : AffineAction G E} {x : E}

section localGauge

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Implicit function theorem for gauges, possibly using only a
subspace of the Lie algebra. No freeness hypothesis. -/
theorem implicit_gauge {B : E →L[ℝ] F} {s : F →L[ℝ] Lie G}
    (h : B ∘L a.velocity x ∘L s = .id ℝ _) :
    ∃ f : E → F, f x = 0 ∧ SmoothAt ⊤ f x ∧ ∀ᶠ p in 𝓝 (x, (0 : F)),
      B (a.act (Lie.exp G (s p.2)) p.1 - x) = 0 ↔ f p.1 = p.2 := by
  have hx : Smooth ⊤ (fun y => B (y-x)) :=
    smooth_iff.mpr (B.contDiff.comp (contDiff_id.sub contDiff_const))
  have hf : Smooth ⊤ (fun p : E × F => Lie.exp G (s p.2)) :=
    (Lie.smooth_exp G).comp (smooth_iff.mpr (s.contDiff.comp contDiff_snd))
  have hm : SmoothAt ⊤ (fun p : E × F => B (a.act (Lie.exp G (s p.2)) p.1 - x)) (x, 0) :=
    (hx.comp (a.smooth_act.comp (hf.prodMk smooth_fst))).smoothAt
  apply hm.implicit le_top _ (by simp)
  have hv : HasFDerivAt _ (a.velocity x) (s 0) := s.map_zero ▸ a.hasFDerivAt_velocity x
  have hd : HasFDerivAt (fun y => B (a.act (Lie.exp G (s y)) x - x)) _ 0 :=
    B.hasFDerivAt.comp 0 ((hv.comp 0 s.hasFDerivAt).sub_const _)
  rw [hd.fderiv, h]
  exact ⟨.refl .., rfl⟩

theorem exists_gauge (a : AffineAction G E) (x : E) (B : E →L[ℝ] F) (s : F →L[ℝ] Lie G)
    (h : B ∘L a.velocity x ∘L s = .id ℝ _) :
    ∃ f : E → G, SmoothAt ⊤ f x ∧ f x = 1 ∧ ∀ᶠ y in 𝓝 x, B (a.act (f y) y - x) = 0 := by
  obtain ⟨f, h0, hf, he⟩ := implicit_gauge h
  refine ⟨fun y => Lie.exp G (s (f y)),
    (Lie.smooth_exp G).comp_smoothAt ((smooth_iff.mpr s.contDiff).comp_smoothAt hf), by simp [h0], ?_⟩
  have ht : Tendsto (fun y => (y, f y)) (𝓝 x) (𝓝 (x, 0)) := by
    rw [← h0]
    exact tendsto_id.prodMk_nhds hf.continuousAt
  filter_upwards [ht.eventually he] with _ hy
  exact hy.mpr rfl

end localGauge

variable {B : E →L[ℝ] Lie G}

private theorem local_gauge (h : B ∘L a.velocity x = .id ℝ _) :
    ∃ f : E → G, SmoothAt ⊤ f x ∧ f x = 1 ∧ ∀ᶠ p in 𝓝 (x, (1 : G)),
      B (a.act p.2 p.1 - x) = 0 ↔ f p.1 = p.2 := by
  obtain ⟨k, h0, hk, he⟩ := implicit_gauge (s := .id ℝ _) h
  refine ⟨fun y => Lie.exp G (k y), (Lie.smooth_exp G).comp_smoothAt hk, by simp [h0], ?_⟩

  have htl : Tendsto (Lie.log G) (𝓝 1) (𝓝 0) := by
    simpa using (Lie.smoothAt_log G).continuousAt.tendsto
  have htk : Tendsto k (𝓝 x) (𝓝 0) := by rw [← h0]; exact hk.continuousAt
  have ht₁ := continuous_fst.tendsto (x, (1 : G))
  have ht₂ := continuous_snd.tendsto (x, (1 : G))
  filter_upwards [(ht₁.prodMk_nhds (htl.comp ht₂)).eventually he,
    ht₂.eventually (Lie.exp_log_ee G), (htk.comp ht₁).eventually (Lie.log_exp_ee G)]
    with p he he₂ he₁
  simp only [ContinuousLinearMap.id_apply, Function.comp_apply, he₂] at he he₁
  rw [he]
  exact ⟨fun e => by rw [e, he₂], fun e => by rw [← e, he₁]⟩

omit [LieGroup G] in
/-- Upgrade an eventual statement on small gauges to one on gauges connecting
points near a free configuration. -/
theorem Free.eventually_connecting (hx : a.Free x) (hp : a.SequentiallyProper)
    {P : E × G → Prop} (h : ∀ᶠ p in 𝓝 (x, 1), P p) :
    ∀ᶠ p in 𝓝 (x, x), ∀ g, a.act g p.1 = p.2 → P (p.1, g) := by
  by_contra hn
  obtain ⟨p, ht, hp'⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  push Not at hp'
  choose g he hn using hp'
  have hy : Tendsto (fun n => a.act (g n) (p n).1) atTop (𝓝 x) := by
    simpa only [he] using ht.snd_nhds
  obtain ⟨φ, b, hφ, hg⟩ := hp ht.fst_nhds hy
  have hb : a.act b x = x :=
    tendsto_nhds_unique
      ((a.continuous_act.tendsto (b, x)).comp
        (hg.prodMk_nhds (ht.fst_nhds.comp hφ.tendsto_atTop)))
      (hy.comp hφ.tendsto_atTop)
  obtain rfl := hx hb
  obtain ⟨n, hP⟩ := (((ht.fst_nhds.comp hφ.tendsto_atTop).prodMk_nhds hg).eventually h).exists
  exact hn (φ n) hP

private theorem local_slice (hp : a.SequentiallyProper) (hx : a.Free x)
    (h : B ∘L a.velocity x = .id ℝ _) :
    ∃ f : E → G, ∃ s : Set E, IsOpen s ∧ x ∈ s ∧
      (∀ y ∈ s, SmoothAt ⊤ f y ∧ B (a.act (f y)⁻¹ y - x) = 0 ∧ (f y = 1 ↔ B (y-x)=0)) ∧
      ∀ y ∈ s, ∀ g, a.act g y ∈ s → f (a.act g y) = g * f y := by
  obtain ⟨f, hf, h0, he⟩ := local_gauge h
  have ht : Tendsto f (𝓝 x) (𝓝 1) := by rw [← h0]; exact hf.continuousAt
  have he₁ : ∀ᶠ y in 𝓝 x, B (a.act (f y) y - x) = 0 := by
    filter_upwards [(tendsto_id.prodMk_nhds ht).eventually he] with _ k
    exact k.mpr rfl
  have he₂ : ∀ᶠ y in 𝓝 x, B (y-x)=0 ↔ f y = 1 := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he] with y k
    simpa using k
  have he₃ : ∀ᶠ p in 𝓝 (x,(1 : G)), f p.1 = f (a.act p.2 p.1) * p.2 := by
    have hc : Tendsto (fun p => a.act p.2 p.1) (𝓝 (x,(1 : G))) (𝓝 x) := by
      simpa using! (a.continuous_act.comp (continuous_snd.prodMk continuous_fst)).tendsto (x, 1)

    have hd : Tendsto (fun p => f (a.act p.2 p.1) * p.2) (𝓝 (x,(1 : G))) (𝓝 1) := by
      simpa using (ht.comp hc).mul (continuous_snd.tendsto (x, 1))
    filter_upwards [hc.eventually he₁,
      ((continuous_fst.tendsto _).prodMk_nhds hd).eventually he] with p h₁ h₂
    exact h₂.mp (by simpa only [mul_act])
  have hg := hx.eventually_connecting hp he₃
  rw [nhds_prod_eq] at hg
  obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.mp hg
  obtain ⟨s, hs, hso, hx⟩ := mem_nhds_iff.mp (inter_mem (hf.eventually.and (he₁.and he₂))
    (inter_mem hu hv))
  refine ⟨fun y => (f y)⁻¹, s, hso, hx, fun y hy => ?_, fun y hy g hg => ?_⟩
  · obtain ⟨⟨k, l, m⟩,_⟩ := hs hy
    exact ⟨k.ginv, by rwa [inv_inv], by rw [inv_eq_one, m]⟩
  · have h' : f y = f (a.act g y) * g := @huv (y, a.act g y) ⟨(hs hy).2.1,(hs hg).2.2⟩ g rfl
    dsimp only
    rw [h', mul_inv_rev, mul_inv_cancel_left]

theorem Free.exists_slice (hx : a.Free x) (hp : a.SequentiallyProper)
    (hB : B ∘L a.velocity x = .id ℝ _) : Nonempty (a.Slice x B) := by
  classical
  obtain ⟨f, s, hso, hxs, hf, hff⟩ := local_slice hp hx hB
  have hex (y : E) : ∃ t, ∀ g, a.act g y ∈ s → t = g⁻¹ * f (a.act g y) := by
    by_cases h : ∃ k, a.act k y ∈ s
    · obtain ⟨k, hk⟩ := h
      refine ⟨k⁻¹ * f (a.act k y), fun g hg => ?_⟩
      have he : a.act (k*g⁻¹) (a.act g y) = a.act k y := by rw [mul_act, inv_act_act]
      rw [← he, hff _ hg _ (by rwa [he]), mul_assoc, inv_mul_cancel_left]
    · exact ⟨1, fun g hg => (h ⟨g, hg⟩).elim⟩
  choose t ht using hex
  let U := a.orbitProjection ⁻¹' (a.orbitProjection '' s)
  have hg {y : E} (hy : y ∈ U) : ∃ g, a.act g y ∈ s := by
    obtain ⟨z, hz, h⟩ := hy
    obtain ⟨g, rfl⟩ := a.q_eq_q.mp h.symm
    exact ⟨g, hz⟩

  exact ⟨{
    U := U
    gauge := t
    isOpen := (a.isOpenMap_q s hso).preimage a.continuous_q
    stable := a.stable_preimage _
    mem := mem_image_of_mem _ hxs
    smooth := by
      intro y hy
      obtain ⟨g, k⟩ := hg hy
      have ha : Smooth ⊤ (a.act g) := a.smooth_act.comp (smooth_const.prodMk smooth_id)
      have h : SmoothAt ⊤ (fun z => g⁻¹ * f (a.act g z)) y :=
        smoothAt_const.gmul ((hf _ k).1.comp ha.smoothAt)
      have ht' : t =ᶠ[𝓝 y] fun z => g⁻¹ * f (a.act g z) := by
        filter_upwards [(ha.continuous.tendsto y) (hso.mem_nhds k)]
          with z hz using ht z g hz
      exact (h.congr_of_eventuallyEq ht').smoothWithin
    gauge_act g {y} hy := by
      obtain ⟨k, hk⟩ := hg hy
      have he : a.act (k*g⁻¹) (a.act g y) = a.act k y := by rw [mul_act, inv_act_act]
      rw [ht y k hk, ht _ (k*g⁻¹) (by rwa [he]), he, mul_inv_rev, inv_inv, mul_assoc]
    local_iff := by
      filter_upwards [hso.mem_nhds hxs] with y hy
      rw [ht _ 1 (by simpa), one_act, inv_one, one_mul]
      exact (hf y hy).2.2
    aligned {y} hy := by
      obtain ⟨k, hk⟩ := hg hy
      rw [ht _ k hk, mul_inv_rev, inv_inv, mul_act]
      exact (hf _ hk).2.1
    left := hB
  }⟩

theorem Regular.exists_slice (ha : a.Regular) (hx : a.Free x)
    (hB : B ∘L a.velocity x = .id ℝ _) : Nonempty (a.Slice x B) :=
  hx.exists_slice ha.proper hB

open ContinuousLinearMap in
theorem Regular.exists_left (ha : a.Regular) (hx : a.Free x) :
    ∃ B : E →L[ℝ] Lie G, B ∘L a.velocity x = .id ℝ _ := by
  obtain ⟨C, hC⟩ := ha.split
  have h : IsCompactOperator (C ∘L a.velocity x - ContinuousLinearMap.id ℝ (Lie G)) := by
    have he : C ∘L a.velocity x - ContinuousLinearMap.id ℝ (Lie G) =
        C ∘L (a.velocity x - a.velocity 0) + (C ∘L a.velocity 0 - ContinuousLinearMap.id ℝ (Lie G)) := by
      rw [comp_sub, sub_add_sub_cancel]
    rw [he]
    exact ((ha.compact_velocity_sub _ _).clm_comp C).add hC
  obtain ⟨B, hB⟩ := OperatorPair.exists_leftInverse h hx.injective_velocity
  exact ⟨B, ContinuousLinearMap.ext hB⟩

theorem Regular.has_slice (ha : a.Regular) (hx : a.Free x) :
    ∃ B : E →L[ℝ] Lie G, Nonempty (a.Slice x B) := by
  obtain ⟨B, hB⟩ := ha.exists_left hx
  exact ⟨B, ha.exists_slice hx hB⟩

namespace Slice
variable (s : a.Slice x B) {y : E}

theorem free (hy : y ∈ s.U) : a.Free y := by
  intro g h
  exact mul_right_cancel (by rw [← s.gauge_act g hy, h, one_mul])

@[simp]
theorem gauge_self : s.gauge x = 1 := s.local_iff.self_of_nhds.mpr (by simp)

@[simp]
theorem proj_self : s.proj x = x := by simp [proj]

theorem proj_act (g : G) (hy : y ∈ s.U) :
    s.proj (a.act g y) = s.proj y := by
  unfold proj
  rw [s.gauge_act g hy, mul_inv_rev, mul_act, inv_act_act]

@[simp]
theorem q_proj (y : E) : a.orbitProjection (s.proj y) = a.orbitProjection y := a.q_act ..

theorem proj_mem (hy : y ∈ s.U) : s.proj y ∈ s.U :=
  s.stable _ hy

theorem proj_aligned (hy : y ∈ s.U) : B (s.proj y - x) = 0 :=
  s.aligned hy

theorem eventually_proj : ∀ᶠ y in 𝓝 x, B (y-x) = 0 → s.proj y = y := by
  filter_upwards [s.local_iff] with y h k
  simp [proj, h.mpr k]

theorem mem_nhds : s.U ∈ 𝓝 x := s.isOpen.mem_nhds s.mem

theorem smoothOn_proj : SmoothOn ⊤ s.proj s.U :=
  a.smooth_act.comp_smoothOn (s.smooth.ginv.prodMk smoothOn_id)

theorem tendsto_proj : Tendsto s.proj (𝓝 x) (𝓝 x) := by
  simpa using (s.smoothOn_proj.smoothAt s.mem_nhds).continuousAt.tendsto

theorem tendsto_gauge : Tendsto s.gauge (𝓝 x) (𝓝 1) := by
  simpa using (s.smooth.smoothAt s.mem_nhds).continuousAt.tendsto

private theorem derivatives :
    HasFDerivAt (Lie.log G ∘ s.gauge) B x ∧
    HasFDerivAt s.proj (ContinuousLinearMap.id ℝ E - a.velocity x ∘L B) x := by
  obtain ⟨D, hD⟩ := ((Lie.smoothAt_log G).comp_of_eq
    (s.smooth.smoothAt s.mem_nhds) s.gauge_self).contDiffAt.differentiableAt (by simp)
  obtain ⟨P, hP⟩ := (s.smoothOn_proj.smoothAt s.mem_nhds).contDiffAt.differentiableAt (by simp)
  have e : a.velocity x ∘L D + P = .id ℝ E := by
    have h := a.hasFDerivAt_exp_act hD hP (by simp)
    rw [s.proj_self] at h
    refine h.unique ((hasFDerivAt_id x).congr_of_eventuallyEq ?_)
    filter_upwards [s.tendsto_gauge.eventually (Lie.exp_log_ee G)] with y hy
    simp [hy, proj]
  have h : B ∘L P = 0 := by
    refine (B.hasFDerivAt.comp x (hP.sub_const x)).unique
      ((hasFDerivAt_const (0 : Lie G) x).congr_of_eventuallyEq ?_)
    filter_upwards [s.mem_nhds] with y hy using s.aligned hy
  have hb := congrArg (fun T => B ∘L T) e
  open ContinuousLinearMap in
    rw [comp_add, ← comp_assoc, s.left, h, add_zero, id_comp, comp_id] at hb
  obtain rfl : D = B := hb
  exact ⟨hD, by rwa [← e, add_sub_cancel_left]⟩

theorem hasFDerivAt_gauge : HasFDerivAt (Lie.log G ∘ s.gauge) B x :=
  s.derivatives.1

theorem hasFDerivAt_proj :
    HasFDerivAt s.proj (ContinuousLinearMap.id ℝ E - a.velocity x ∘L B) x :=
  s.derivatives.2

theorem fderiv_proj :
    fderiv ℝ s.proj x = ContinuousLinearMap.id ℝ E - a.velocity x ∘L B :=
  s.hasFDerivAt_proj.fderiv

end Slice

theorem Regular.isOpen_free (ha : a.Regular) : IsOpen {x | a.Free x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨B,⟨s⟩⟩ := ha.has_slice hx
  exact mem_of_superset s.mem_nhds (fun _ => s.free)

theorem Regular.eventually_slice (ha : a.Regular) (hx : a.Free x)
    (hB : B ∘L a.velocity x = .id ℝ _) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ g, a.act g y ∈ U ∧ B (a.act g y - x) = 0 := by
  obtain ⟨s⟩ := ha.exists_slice hx hB
  filter_upwards [s.tendsto_proj hU, s.mem_nhds] with y hy hk
  exact ⟨_, hy, s.aligned hk⟩

end Yamabe.Gauge.AffineAction

end

end

end OAI

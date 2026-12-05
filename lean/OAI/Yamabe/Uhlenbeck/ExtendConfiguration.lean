module

public import OAI.Yamabe.Uhlenbeck.LimitFrames
public import OAI.Yamabe.Uhlenbeck.CompactnessArgument
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity

namespace OAI

/-!
# Extending monopole fields

Given limiting frames, extend configurations (`extend_config`) and
relative gauges (`extend_iso`). Uses a rotation connection for forming
the combined connection.
-/

namespace Yamabe.Uhlenbeck.Compactness.Extension
open Manifolds Monopole Filter Topology Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

variable {X E : Type} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  [FiniteDimensional ℝ E] [RegularModel X ⊤]
  {s u : Set X} {B C : Bundle X SpinGaugeGroup} {z w : Configuration X} {x : X}
  {α : Connection X SO4}

/-! ## Configurations and frames as germs -/

section

variable {k j : X → SpinGaugeGroup}

omit [FiniteDimensional ℝ E] in
theorem xa_act (hb : B.RegularAt ⊤ x) (hc : C.RegularAt ⊤ x)
    (hk : B.SmoothBundleMapAt C ⊤ k x) (hz : B.SmoothConfigAt ⊤ z x) :
    C.SmoothConfigAt ⊤ (B.act C k z) x :=
  hz.act (hb.of_le le_top) (hc.of_le le_top) (hk.of_le le_top)

omit [FiniteDimensional ℝ E] in
theorem act_congr (e : k =ᶠ[𝓝 x] j) :
    B.act C k z x = B.act C j z x :=
  Bundle.actWithin_congr (mem_univ x) (by rwa [nhdsWithin_univ]) rfl

omit [FiniteDimensional ℝ E] in
theorem compose_act {D : Bundle X SpinGaugeGroup}
    (hb : B.RegularAt ⊤ x) (hc : C.RegularAt ⊤ x) (hd : D.RegularAt ⊤ x)
    (hk : B.SmoothBundleMapAt C ⊤ k x) (hj : C.SmoothBundleMapAt D ⊤ j x)
    (e : B.act C k z x = w x) :
    B.act D (j * k) z x = C.act D j w x :=
  (Bundle.actWithin_mul (mem_univ x) uniqueDiffOnLeaves_univ (hb.of_le le_top) (hc.of_le le_top)
    (hd.of_le le_top) (hk.of_le le_top) (hj.of_le le_top) z).trans
    (Bundle.actWithin_congr (mem_univ x) .rfl e)

omit [FiniteDimensional ℝ E] in
/-- Undoing a gauge by the (new) frame. The new bundle needs
only coincide in one row. -/
theorem undo_act (hb : B.RegularAt ⊤ x)
    (row : C.frame x = B.frame x)
    (hk : B.SmoothBundleMapAt 1 ⊤ k x) (e : B.act 1 k z x = w x)
    (hj : j =ᶠ[𝓝 x] k⁻¹) :
    (1 : Bundle X SpinGaugeGroup).act C j w x = z x := by
  have row' : C.adjointGaugeBundle.frame x = B.adjointGaugeBundle.frame x := congrArg (SpinGaugeGroup.adj ∘ ·) row
  have rep : (1 : Bundle X SpinGaugeGroup).act C j w x = (1 : Bundle X SpinGaugeGroup).act B j w x := by
    refine Prod.ext ?_ (Eq.refl (SpinGaugeGroup.pos (j x) (w.v x)))
    change (1 : Bundle X SpinGaugeGroup).adjointGaugeBundle.gauge C.adjointGaugeBundle _ _ x =
           (1 : Bundle X SpinGaugeGroup).adjointGaugeBundle.gauge B.adjointGaugeBundle _ _ x
    unfold Bundle.gauge Bundle.gaugeWithin
    rw [row']
  rw [rep]
  exact (Bundle.actWithin_congr (mem_univ x) (by rwa [nhdsWithin_univ]) e.symm).trans
    (Bundle.actWithin_inv_actWithin (mem_univ x) uniqueDiffOnLeaves_univ (hb.of_le le_top) Bundle.regularWithin_one
      (hk.of_le le_top) z)

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem eq_xa_dense (hx : x ∈ closure u)
    (hz : B.SmoothConfigAt ⊤ z x) (hw : B.SmoothConfigAt ⊤ w x) (e : z =ᶠ[𝓝[u] x] w) :
    z x = w x :=
  Prod.ext (eq_ca_dense hx hz.A hw.A (e.fun_comp Prod.fst))
    (eq_va_dense hx hz.v hw.v (e.fun_comp Prod.snd))

omit [FiniteDimensional ℝ E] in
theorem ca_join (hb : B.RegularAt ⊤ x)
    (ha : B.rotationBundle.SmoothConnectionAt ⊤ α x) (hz : B.SmoothConfigAt ⊤ z x) :
    B.SmoothConnectionAt ⊤ (joinConn α z.A) x :=
  (Bundle.smoothConnectionAt_joinConn_iff (hb.of_le le_top)).mpr ⟨ha, hz.A⟩

omit [FiniteDimensional ℝ E] in
theorem eq_join {β : Connection X SO4} (hk : B.SmoothBundleMapAt C ⊤ k x)
    (ha : B.rotationBundle.gauge C.rotationBundle (SpinGaugeGroup.rot ∘ k) α x = β x)
    (hz : B.act C k z x = w x) :
    B.gauge C k (joinConn α z.A) x = joinConn β w.A x :=
  (Bundle.gaugeWithin_joinConn (mem_univ x) uniqueDiffOnLeaves_univ (hk.of_le le_top) α z.A).trans
    (joinConn_congr ha (congrArg Prod.fst hz))

variable {P Q : Bundle X SO4} {g h : X → SO4}

omit [FiniteDimensional ℝ E] in
theorem gauge_congr (e : g =ᶠ[𝓝 x] h) :
    P.gauge Q g α x = P.gauge Q h α x :=
  Bundle.gaugeWithin_congr (mem_univ x) (by rwa [nhdsWithin_univ]) rfl

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem gauge_one : P.gauge P 1 α = α :=
  Bundle.gaugeWithin_one

omit [FiniteDimensional ℝ E] in
theorem frame_rotation (hp : P.RegularAt ⊤ x) (ha : P.SmoothConnectionAt ⊤ α x) :
    ∃ β, (1 : Bundle X SpinGaugeGroup).rotationBundle.SmoothConnectionAt ⊤ β x ∧
      P.gauge (1 : Bundle X SpinGaugeGroup).rotationBundle (P.frame x)⁻¹ α = β := by
  rw [Bundle.rotationBundle_one]
  exact ⟨_, Bundle.SmoothConnectionWithin.gaugeWithin ha (mem_univ x) uniqueDiffOnLeaves_univ
    (hp.of_le le_top) Bundle.regularWithin_one Bundle.smoothFrameAt_frame.smoothBundleMapAt.inv, rfl⟩

end

/-! ## Extending configurations -/

section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)} {v : X → W}

/-- Components of a limiting frame. -/
structure Chart (B : Bundle X SpinGaugeGroup) (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W))
    (z : Configuration X) (v : X → W) (u : Set X) (x : X) (k : X → SpinGaugeGroup) : Prop where
  gauge : ∀ᶠ y in 𝓝[u] x, B.SmoothBundleMapAt 1 ⊤ k y
  rot : (SpinGaugeGroup.rot ∘ k) =ᶠ[𝓝[u] x] (B.rotationBundle.frame x)⁻¹
  config : ∃ w, (1 : Bundle X SpinGaugeGroup).SmoothConfigAt ⊤ w x ∧ B.act 1 k z =ᶠ[𝓝[u] x] w
  aux : ∃ g, SmoothAt ⊤ g x ∧ ∀ᶠ y in 𝓝[u] x, ρ (k y) (v y) = g y

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
theorem chart_old (hb : B.RegularAt ⊤ x)
    (hz : B.SmoothConfigAt ⊤ z x) (hv : (B.push ρ).SmoothSectionAt ⊤ v x) :
    Chart B ρ z v u x (B.frame x)⁻¹ := by
  constructor
  · filter_upwards [hb.eventually_frame.filter_mono nhdsWithin_le_nhds]
      with y hy using hy.smoothBundleMapAt.inv
  · exact .of_forall fun y => map_inv SpinGaugeGroup.rot _
  · exact ⟨_, xa_act hb Bundle.regularAt_one Bundle.smoothFrameAt_frame.smoothBundleMapAt.inv hz, .rfl⟩
  · refine ⟨fun y => (ρ (B.frame x y)).symm (v y), hv, .of_forall fun y => ?_⟩
    rw [Pi.inv_apply, map_inv]
    rfl

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ W] in
theorem exists_chart (h : AugmentedLimitFrame B ρ z v u x) : ∃ k, Chart B ρ z v u x k := by
  obtain ⟨k, w, g, hw, hg, e⟩ := h
  exact ⟨k,
    e.mono (fun _ h => h.1),
    e.mono (fun _ h => h.2.1),
    ⟨w, hw, e.mono fun _ h => h.2.2.1⟩,
    ⟨g, hg, e.mono fun _ h => h.2.2.2⟩⟩

omit [Space X] in
theorem germ_open {Y : Type} {f g : X → Y} (hu : IsOpen u)
    (h : f =ᶠ[𝓝[u] x] g) : ∀ᶠ y in 𝓝[u] x, f =ᶠ[𝓝 y] g := by
  filter_upwards [eventually_eventually_nhdsWithin.mpr h, eventually_mem_nhdsWithin] with y hy hyu
  rwa [← hu.nhdsWithin_eq hyu]

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
/-- In a limiting frame, in addition to the configuration, the
joint connection extends. -/
theorem Chart.join {k : X → SpinGaugeGroup} (hk : Chart B ρ z v u x k) (hu : IsOpen u)
    (hp : B.rotationBundle.RegularAt ⊤ x) (ha : B.rotationBundle.SmoothConnectionAt ⊤ α x) :
    ∃ c, (1 : Bundle X SpinGaugeGroup).SmoothConnectionAt ⊤ c x ∧ ∀ᶠ y in 𝓝[u] x,
      B.SmoothBundleMapAt 1 ⊤ k y ∧ B.gauge 1 k (joinConn α z.A) y = c y := by
  obtain ⟨w, hw, ew⟩ := hk.config
  obtain ⟨β, hβ, eβ⟩ := frame_rotation hp ha
  refine ⟨_, ca_join Bundle.regularAt_one hβ hw, ?_⟩
  filter_upwards [hk.gauge, germ_open hu hk.rot, ew] with y hk ek ez
  exact ⟨hk, eq_join hk ((gauge_congr ek).trans (congrFun eβ y)) ez⟩

section
variable {k : X → X → SpinGaugeGroup}

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
/-- Local extension on the new bundle. -/
theorem Chart.config_ext (hk : Chart B ρ z v u x (k x))
    (hu : IsOpen u) (hb : ∀ y ∈ u, B.RegularAt ⊤ y)
    (hx : x ∈ s) (hc : IsExtension SpinGaugeGroup.rot s u B C k) :
    ∃ w, C.SmoothConfigAt ⊤ w x ∧ w =ᶠ[𝓝[u] x] z := by
  obtain ⟨w, hw, ew⟩ := hk.config
  refine ⟨_, xa_act Bundle.regularAt_one (hc.good hx) Bundle.smoothFrameAt_frame.smoothBundleMapAt hw, ?_⟩
  filter_upwards [hk.gauge, germ_open hu (hc.frame hx), ew, eventually_mem_nhdsWithin]
    with y h e ew hy
  exact undo_act (hb y hy) (hc.preserved fun h => h.2 hy) h ew e

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ W] in
theorem Chart.aux_ext (hk : Chart B ρ z v u x (k x))
    (hx : x ∈ s) (hc : IsExtension SpinGaugeGroup.rot s u B C k) :
    ∃ g, SmoothAt ⊤ g x ∧
      ∀ᶠ y in 𝓝[u] x, ((C.push ρ).frame x y).symm (v y) = g y := by
  obtain ⟨g, hg, eg⟩ := hk.aux
  refine ⟨g, hg, ?_⟩
  filter_upwards [hc.frame hx, eg] with y hy ey
  rw [Bundle.frame_push, hy, Pi.inv_apply, map_inv]
  exact ey

end

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
public theorem extend_config (hs : IsOpen s) (hu : IsOpen u)
    (hd : s ⊆ closure u) (ho : u ⊆ s)
    (can : CanGlue SpinGaugeGroup s u)
    (hb : ∀ x ∈ u, B.RegularAt ⊤ x)
    (hp : ∀ x ∈ s, B.rotationBundle.RegularAt ⊤ x)
    (ha : ∀ x ∈ s, B.rotationBundle.SmoothConnectionAt ⊤ α x)
    (hz : ∀ x ∈ u, B.SmoothConfigAt ⊤ z x)
    (hv : ∀ x ∈ u, (B.push ρ).SmoothSectionAt ⊤ v x)
    (hl : ∀ x ∈ s \ u, AugmentedLimitFrame B ρ z v u x) :
    ∃ C : Bundle X SpinGaugeGroup, ∃ z' v',
      C.rotationBundle = B.rotationBundle ∧
      (∀ x ∈ s, C.RegularAt ⊤ x ∧ C.SmoothConfigAt ⊤ z' x ∧ (C.push ρ).SmoothSectionAt ⊤ v' x) ∧
      ∀ x ∉ s \ u, C.frame x = B.frame x ∧ z' x = z x ∧ v' x = v x := by
  have charts (x) : ∃ k, (x ∈ s → Chart B ρ z v u x k) ∧
      (x ∈ u → k = (B.frame x)⁻¹) := by
    by_cases h : x ∈ u
    · exact ⟨_, fun _ => chart_old (hb x h) (hz x h) (hv x h), fun _ => rfl⟩
    by_cases h' : x ∈ s
    · obtain ⟨k, hk⟩ := exists_chart (hl x ⟨h', h⟩)
      exact ⟨k, fun _ => hk, fun hx => (h hx).elim⟩
    · exact ⟨_, fun hx => (h' hx).elim, fun _ => rfl⟩
  choose k hk old using charts
  obtain ⟨C, hc⟩ := extend_bundle_of_conn (ρ := SpinGaugeGroup.rot)
    hs hu hd ho can hb hp old (fun x hx => (hk x hx).rot)
    _ (fun x hx => (hk x hx).join hu (hp x hx) (ha x hx))
  obtain ⟨v', hv', ev'⟩ := extend_va hs hd
    (fun _ hx => (hc.good hx).push ρ)
    (fun x hx => (hk x hx).aux_ext hx hc)
  obtain ⟨z', hz', ez'⟩ := extend_field (C.SmoothConfigAt ⊤) hs
    (fun _ _ hx hz => hz.eventually ((hc.good hx).of_le le_top))
    (fun _ _ _ _ hz => hz.congr_of_eventuallyEq)
    (fun _ _ _ hx => eq_xa_dense (hd hx))
    (fun x hx => (hk x hx).config_ext hu hb hx hc)
  exact ⟨C, z', v', hc.rot,
    fun x hx => ⟨hc.good hx, hz' x hx, hv' x hx⟩,
    fun x hx => ⟨hc.preserved hx, ez' x hx, ev' x hx⟩⟩

end

/-! ## Relative gauges -/

section ExtendIso

variable {k : X → SpinGaugeGroup}

omit [FiniteDimensional ℝ E] in
public theorem iso_to_frame
    (hb : ∀ y ∈ u, B.RegularAt ⊤ y)
    (hc : C.RegularAt ⊤ x) (hw : C.SmoothConfigAt ⊤ w x)
    (hr : B.rotationBundle = C.rotationBundle)
    (hk : ∀ᶠ y in 𝓝[u] x, B.SmoothBundleMapAt C ⊤ k y ∧ SpinGaugeGroup.rot (k y) = 1 ∧ B.act C k z y = w y) :
    LimitFrame B z u x := by
  refine ⟨(C.frame x)⁻¹ * k, _,
    xa_act hc Bundle.regularAt_one Bundle.smoothFrameAt_frame.smoothBundleMapAt.inv hw, ?_⟩
  filter_upwards [hk, hc.eventually.filter_mono nhdsWithin_le_nhds,
    hc.eventually_frame.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
    with y hk hy hf hu
  refine ⟨hf.smoothBundleMapAt.inv.mul hk.1, ?_, ?_⟩
  · rw [Pi.mul_apply, Pi.inv_apply, map_mul, hk.2.1, mul_one, map_inv, hr]
    rfl
  · exact compose_act (hb y hu) hy Bundle.regularAt_one hk.1 hf.smoothBundleMapAt.inv hk.2.2

omit [FiniteDimensional ℝ E] in
public theorem extend_iso
    (hs : IsOpen s) (hu : IsOpen u)
    (hd : s ⊆ closure u)
    (fill : ∀ x ∈ s, Fillable SpinGaugeGroup u x)
    (hb : ∀ x ∈ s, B.RegularAt ⊤ x)
    (hc : ∀ x ∈ s, C.RegularAt ⊤ x)
    (hr : B.rotationBundle = C.rotationBundle)
    (ha : ∀ x ∈ s, B.rotationBundle.SmoothConnectionAt ⊤ α x)
    (hz : ∀ x ∈ s, B.SmoothConfigAt ⊤ z x)
    (hw : ∀ x ∈ s, C.SmoothConfigAt ⊤ w x)
    (hk : ∀ x ∈ u, B.SmoothBundleMapAt C ⊤ k x)
    (kr : ∀ x ∈ u, SpinGaugeGroup.rot (k x) = 1)
    (kz : Set.EqOn (B.act C k z) w u) :
    ∃ k', (∀ x ∈ s, B.SmoothBundleMapAt C ⊤ k' x) ∧ (∀ x ∈ s, SpinGaugeGroup.rot (k' x) = 1) ∧
      Set.EqOn (B.act C k' z) w s ∧ ∀ x ∉ s \ u, k' x = k x := by
  have ha' : ∀ x ∈ s, C.rotationBundle.SmoothConnectionAt ⊤ α x := hr ▸ ha
  -- Apply fillability to the joint connections.
  have loc (x) (hx : x ∈ s) : ∃ g, B.SmoothBundleMapAt C ⊤ g x ∧ g =ᶠ[𝓝[u] x] k := by
    apply fill x hx (hb x hx) (hc x hx)
      (ca_join (hb x hx) (ha x hx) (hz x hx))
      (ca_join (hc x hx) (ha' x hx) (hw x hx))
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    refine ⟨hk y hy, eq_join (hk y hy) ?_ (kz hy)⟩
    have e : SpinGaugeGroup.rot ∘ k =ᶠ[𝓝 y] 1 :=
      (eventually_mem_set.mpr (hu.mem_nhds hy)).mono kr
    rw [gauge_congr e, hr, gauge_one]
  obtain ⟨g, hg, eg⟩ := extend_field (B.SmoothBundleMapAt C ⊤) hs
    (fun _ _ hx h => h.eventually (hb _ hx) (hc _ hx))
    (fun _ _ _ _ h => h.congr_of_eventuallyEq)
    (fun _ _ _ hx => eq_gauge_dense (hd hx))
    loc
  -- Identities extend by continuity in frames.
  have eu (x) (hx : x ∈ u) : g x = k x := eg x (fun h => h.2 hx)
  refine ⟨g, hg, ?_, ?_, eg⟩
  · intro x hx
    have h : B.rotationBundle.SmoothBundleMapAt C.rotationBundle ⊤ (fun _ => 1) x := by rw [hr]; exact Bundle.smoothBundleMapAt_one
    apply eq_gauge_dense (hd hx) ((hg x hx).push SpinGaugeGroup.rot) h
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    rw [eu y hy, kr y hy]
  · intro x hx
    apply eq_xa_dense (hd hx) (xa_act (hb x hx) (hc x hx) (hg x hx) (hz x hx)) (hw x hx)
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    have e : g =ᶠ[𝓝 y] k := (eventually_mem_set.mpr (hu.mem_nhds hy)).mono eu
    exact (act_congr e).trans (kz hy)

end ExtendIso

end Yamabe.Uhlenbeck.Compactness.Extension

end OAI

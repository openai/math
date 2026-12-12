module

public import OAI.Yamabe.TorusCap.Marking.LabelData
public import OAI.Yamabe.Manifolds.Bundle.ConfigFamilies
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Monopole.TorusLieCoord
public import OAI.Yamabe.Manifolds.FilterLimit.Space
public import OAI.Yamabe.TorusCap.NullHomotopy
public import OAI.Yamabe.TorusCap.Marking.LabelCore
import OAI.Yamabe.TorusCap.DiskBundle.Space
import OAI.Yamabe.Monopole.TorusNullHomotopy
import OAI.Yamabe.Monopole.WindingRealization
import OAI.Yamabe.Monopole.TorusExp
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Localization.LiftedHolonomyConfiguration
import OAI.Yamabe.TorusCap.Chambers.LabelRoots
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.TorusCap.Chambers.Labels

/-!
Winding and lifted holonomy control the action of gauge transformations on marked
configurations.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.TorusCap.Marking.Label

open Yamabe.Monopole Yamabe.Manifolds Yamabe.TorusCap.Chambers
open Filter Topology
open scoped Real

/-! ## Exponential in turns -/

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.liftedExponential_eq (t : TorusAngles) :
    Lie.exp UniversalGaugeCover ((2 * π : ℝ) • TorusAngles.lie t) = liftedExponential t := by
  -- Both sides continuous lifts of same parameterized function, equal at zero.
  have h : (fun t : TorusAngles => Lie.exp UniversalGaugeCover ((2 * π : ℝ) • TorusAngles.lie t)) = liftedExponential := by
    apply coverProjection_cover.eq_of_comp_eq ?_ ?_ ?_ 0
    · apply UniversalGaugeCover.ext <;> simp [liftedExponential, TorusAngles.diag]
    · exact (Lie.continuous_exp _).comp (TorusAngles.lie.continuous.const_smul (2 * π))
    · unfold liftedExponential; fun_prop
    · funext t
      rw [Function.comp_apply, Function.comp_apply, coverProjection_liftedExponential]
      change UniversalGaugeCover.toGaugeGroup _ = _
      rw [UniversalGaugeCover.toGau_exp]
      exact TorusAngles.exp_lie _
  exact congrFun h t

/-! ## Gauge winding -/

section Wind

open scoped unitInterval

private def A : ℝ → DiskBundle := DiskBundle.core ∘ CoreTorus.loopA
private def B : ℝ → DiskBundle := DiskBundle.core ∘ CoreTorus.loopB

private theorem smA : Smooth 1 A := (DiskBundle.smooth_core.comp CoreTorus.smooth_loopA).of_le le_top
private theorem smB : Smooth 1 B := (DiskBundle.smooth_core.comp CoreTorus.smooth_loopB).of_le le_top
private theorem A0 : A 0 = DiskBundle.core 0 := rfl
private theorem B0 : B 0 = DiskBundle.core 0 := rfl
private theorem A1 : A 1 = A 0 := by simp [A, CoreTorus.loopA, AddCircle.coe_period]
private theorem B1 : B 1 = B 0 := by simp [B, CoreTorus.loopB, AddCircle.coe_period]

variable {g h : DiskBundle → SpinGaugeGroup}

theorem gauge_coe {n : ℕ∞} (hg : Bundle.Gauge 1 1 n g) :
    SpinGaugeGroup.gauge ∘ (SpinGaugeGroup.vert ∘ g) = g := by
  funext x
  simp [SpinGaugeGroup.gauge_vert, hg.rotationBundle x]

theorem vert_continuous {n : ℕ∞} (hg : Bundle.Gauge 1 1 n g) :
    Continuous (SpinGaugeGroup.vert ∘ g) :=
  SpinGaugeGroup.smooth_vert.continuous.comp (Bundle.smoothFrame_one.mp hg.smoothBundleMap.smoothFrame).continuous

/-- Testing homotopy in GaugeGroup or SpinGaugeGroup is equivalent for these gauges,
as there's a retraction to GaugeGroup. -/
theorem homotopicToOne_vert (hg : Bundle.Gauge 1 1 0 g) :
    HomotopicToOne (SpinGaugeGroup.vert ∘ g) ↔ HomotopicToOne g := by
  constructor
  · intro h
    rw [← gauge_coe hg]
    exact h.map (g := fun _ => SpinGaugeGroup.gauge) (SpinGaugeGroup.gauge.continuous.comp continuous_snd)
      (fun _ => map_one _)
  · exact fun h => h.map (g := fun _ => SpinGaugeGroup.vert)
      (SpinGaugeGroup.smooth_vert.continuous.comp continuous_snd)
      (fun _ => by simp)

theorem homotopicToOne_core {f : DiskBundle → GaugeGroup} (hf : Continuous f) :
    HomotopicToOne (f ∘ DiskBundle.core) ↔ HomotopicToOne f := by
  constructor
  · intro h
    let shrink : I × DiskBundle → DiskBundle := fun q =>
      (⟨(1 - (q.1 : ℝ)) • q.2.1.1, by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr q.1.2.2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ q.1.2.1)).trans q.2.1.2⟩, q.2.2)
    apply (h.comp continuous_snd).of_homotopy (f ∘ shrink)
    · apply hf.comp; unfold shrink; fun_prop
    · simp [shrink]
    · simp [shrink, DiskBundle.core]
  · exact fun h => h.comp (DiskBundle.smooth_core (n := 0)).continuous

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.windingPair_eq_one_iff (hg : Bundle.Gauge 1 1 0 g) :
    windingPair g = 1 ↔ HomotopicToOne g := by
  rw [← homotopicToOne_vert hg, ← homotopicToOne_core (vert_continuous hg), Prod.ext_iff]
  exact (UniversalGaugeCover.null_iff ((vert_continuous hg).comp (DiskBundle.smooth_core (n := 0)).continuous)).symm

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.windingPair_one : windingPair 1 = 1 :=
  (windingPair_eq_one_iff Bundle.Gauge.one).mpr HomotopicToOne.one

theorem windingPair_ker {n : ℕ∞} (hg : Bundle.Gauge 1 1 n g) :
    pairProjection (windingPair g) = 1 := by
  have H (γ : ℝ → DiskBundle) (hγ : Smooth 1 γ) (e : γ 1 = γ 0) :
      coverProjection (UniversalGaugeCover.wind (fun s => SpinGaugeGroup.vert (g (γ s)))) = 1 :=
    UniversalGaugeCover.proj_wind_loop ((vert_continuous hg).comp (hγ.continuous.comp continuous_subtype_val))
      (by simp [e])
  exact Prod.ext (H A smA A1) (H B smB B1)

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.windingPair_mul (hg : Bundle.Gauge 1 1 0 g)
    (hh : Bundle.Gauge 1 1 0 h) :
    windingPair (g * h) = windingPair g * windingPair h := by
  let run (k : DiskBundle → SpinGaugeGroup) (γ : ℝ → DiskBundle) (s : I) := SpinGaugeGroup.vert (k (γ s))
  have H (γ : ℝ → DiskBundle) (hγ : Smooth 1 γ) (e : γ 1 = γ 0) :
      UniversalGaugeCover.wind (run (g * h) γ) =
        UniversalGaugeCover.wind (run g γ) * UniversalGaugeCover.wind (run h γ) := by
    have eq : run (g * h) γ = run g γ * run h γ := by
      funext s
      simp only [run, Pi.mul_apply]
      rw [← SpinGaugeGroup.vert_gauge (SpinGaugeGroup.vert (g _) * SpinGaugeGroup.vert (h _)),
        map_mul, SpinGaugeGroup.gauge_vert, SpinGaugeGroup.gauge_vert, hg.rotationBundle, hh.rotationBundle]
      simp
    rw [eq]
    exact UniversalGaugeCover.wind_mul
      ((vert_continuous hg).comp (hγ.continuous.comp continuous_subtype_val))
      ((vert_continuous hh).comp (hγ.continuous.comp continuous_subtype_val))
      (by simp [run, e])
  exact Prod.ext (H A smA A1) (H B smB B1)

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.windingPair_inv (hg : Bundle.Gauge 1 1 0 g) :
    windingPair (g⁻¹) = (windingPair g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← windingPair_mul (g := g⁻¹) hg.inv hg, inv_mul_cancel, windingPair_one]

/-- Every deck shift is the winding of a smooth gauge; realize on
the torus first then pull back. -/
theorem windingPair_range {w : LiftedPair} (hw : pairProjection w = 1) :
    ∃ g : DiskBundle → SpinGaugeGroup, Bundle.Gauge 1 1 ⊤ g ∧ windingPair g = w := by
  obtain ⟨f, hf, ha, hb⟩ := UniversalGaugeCover.wind_realize
    (a := w.1) (b := w.2) (congrArg Prod.fst hw) (congrArg Prod.snd hw)
  refine ⟨SpinGaugeGroup.gauge ∘ (f ∘ Prod.snd), ⟨?_, ?_⟩, ?_⟩
  · rw [Bundle.smoothBundleMap_one_left, Bundle.smoothFrame_one]
    exact (SpinGaugeGroup.gauge.smooth.comp (hf.comp smooth_snd))
  · simp
  · simp only [windingPair, Function.comp_apply, SpinGaugeGroup.vert_gauge]
    exact Prod.ext ha hb

theorem null_mul {g h : DiskBundle → SpinGaugeGroup} (hg : Bundle.Gauge 1 1 ⊤ g)
    (hh : Bundle.Gauge 1 1 ⊤ h)
    (e : windingPair g * windingPair h = 1) : HomotopicToOne (g * h) := by
  apply (windingPair_eq_one_iff (g := g * h) ((hg.mul hh).of_le le_top)).mp
  rwa [windingPair_mul (hg.of_le le_top) (hh.of_le le_top)]

end Wind

/-! ## Lifted holonomy -/

open Yamabe.Localization.Holonomy

theorem coverProjection_liftedHolonomy {c : Configuration DiskBundle}
    (hc : Bundle.SmoothConfig 1 0 c) :
    pairProjection (liftedHolonomy c) = holonomyPair c := by
  have hA : (1 : Bundle DiskBundle AdjointGaugeGroup).SmoothConnectionOn 0 c.A Set.univ := by
    rw [← Bundle.adjointGaugeBundle_one]
    exact fun x _ => hc.A x
  exact Prod.ext (proj_liftedHolonomy uniqueDiffOnLeaves_univ hA smA.smoothOn (Set.mapsTo_univ _ _))
    (proj_liftedHolonomy uniqueDiffOnLeaves_univ hA smB.smoothOn (Set.mapsTo_univ _ _))

theorem continuousAt_liftedHolonomy
    {T : Type} [TopologicalSpace T] {c : Param T → Configuration DiskBundle} {i : Param T} {n : ℕ∞}
    (h : ∀ x, Bundle.ConfigFamilyAt 1 n c i x) :
    ContinuousAt (fun j => liftedHolonomy (c j)) i := by
  have h0 : ∀ x, Bundle.ConfigFamilyAt 1 0 c i x := fun x =>
    ⟨Bundle.SmoothSectionWithin.of_le (h x).1 zero_le, Bundle.SmoothSectionWithin.of_le (h x).2 zero_le⟩
  exact (Yamabe.Localization.Holonomy.continuousAt_liftedHolonomy h0 smA.smoothOn).prodMk (Yamabe.Localization.Holonomy.continuousAt_liftedHolonomy h0 smB.smoothOn)

theorem tendsto_liftedHolonomy
    {I : Type} {l : Filter I} {c : I → Configuration DiskBundle} {d : Configuration DiskBundle} {n : ℕ∞}
    (h : ∀ x, Bundle.ConfigFamilyAt 1 n (FilterLimit.extend c d) (.limitPoint : FilterLimit l) x) :
    Tendsto (fun i => liftedHolonomy (c i)) l (𝓝 (liftedHolonomy d)) :=
  FilterLimit.continuousAt_limitPoint.mp (continuousAt_liftedHolonomy h)

section Act

variable {p : Slope} {t u : TorusAngles} {c : Configuration DiskBundle} {g : DiskBundle → SpinGaugeGroup}

theorem liftedHolonomy_act (hc : Bundle.SmoothConfig 1 0 c) (hg : Bundle.Gauge 1 1 1 g)
    (h : UniversalGaugeCover) (hh : coverProjection h = SpinGaugeGroup.vert (g (DiskBundle.core 0))) :
    liftedHolonomy (Bundle.act 1 1 g c) =
      windingPair g * ((h, h) * liftedHolonomy c * (h, h)⁻¹) :=
  Prod.ext
    (liftedHolonomy_vertical hc smA.smoothOn A1 hg (b := h) (by rwa [A0]))
    (liftedHolonomy_vertical hc smB.smoothOn B1 hg (b := h) (by rwa [B0]))

theorem conj_act (hc : Bundle.SmoothConfig 1 0 c) (hg : Bundle.Gauge 1 1 1 g) :
    IsConj (windingPair g * liftedHolonomy c) (liftedHolonomy (Bundle.act 1 1 g c)) := by
  obtain ⟨h, hh⟩ := coverProjection_surjective (SpinGaugeGroup.vert (g (DiskBundle.core 0)))
  rw [liftedHolonomy_act hc hg h hh]
  exact isConj_mul_left (isConj_iff.mpr ⟨_, rfl⟩) (kernel_central (windingPair_ker hg))

/-- Gauge action shifts matching classes by winding. -/
theorem near_act (hc : Bundle.SmoothConfig 1 0 c) (hg : Bundle.Gauge 1 1 1 g) {r : ℝ}
    {x : LiftedPair} :
    Near r (liftedHolonomy (Bundle.act 1 1 g c)) (windingPair g * x) ↔ Near r (liftedHolonomy c) x := by
  rw [← near_kernel_iff (windingPair_ker hg) (x := liftedHolonomy c)]
  exact ⟨fun h => h.left (conj_act hc hg).symm, fun h => h.left (conj_act hc hg)⟩

theorem conj_of_two
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) (hu : DiagonalTorus.gauge u.diag ^ p.multiplicity = GaugeGroup.z)
    (hc : Bundle.SmoothConfig 1 0 c) (hg : Bundle.Gauge 1 1 1 g)
    (hm : MarkedConfiguration p t c) (hm' : MarkedConfiguration p u (Bundle.act 1 1 g c)) :
    IsConj (windingPair g * base t) (base u) := by
  have n : Near (separationRadius p) (liftedHolonomy (Bundle.act 1 1 g c)) (windingPair g * base t) :=
    (near_act hc hg).mpr hm
  refine near_unique ?_ (base_core hu) n hm'
  rw [map_mul, windingPair_ker hg, one_mul]
  exact base_core ht

end Act

/-! ## Marking -/

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.mark_of_conj {p : Slope} {t : TorusAngles}
    {c : Configuration DiskBundle}
    (h : IsConj (liftedHolonomy c) (base t)) :
    MarkedConfiguration p t c :=
  Near.of_conj h (separationRadius_pos p)

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.mark_active {c : Configuration DiskBundle}
    (h : liftedHolonomy c = (liftedExponential (-active₂), 1)) :
    MarkedConfiguration .old active₂ c :=
  mark_of_conj (by rw [h]; exact active_neg_conj)

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.permits_of_mark {p : Slope} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    {c : Configuration DiskBundle} (hc : Bundle.SmoothConfig 1 0 c)
    {g : DiskBundle → SpinGaugeGroup} (hg : Bundle.Gauge 1 1 1 g)
    (hm : MarkedConfiguration p t c) (hm' : MarkedConfiguration p t (Bundle.act 1 1 g c)) :
    Permits t (windingPair g) :=
  ⟨windingPair_ker hg, conj_of_two ht ht hc hg hm hm'⟩

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.mark_act_iff {p : Slope} {t : TorusAngles}
    {c : Configuration DiskBundle} (hc : Bundle.SmoothConfig 1 0 c)
    {g : DiskBundle → SpinGaugeGroup} (hg : Bundle.Gauge 1 1 1 g)
    (hw : Permits t (windingPair g)) :
    MarkedConfiguration p t (Bundle.act 1 1 g c) ↔ MarkedConfiguration p t c := by
  change Near (separationRadius p) _ (base t) ↔ Near (separationRadius p) (liftedHolonomy c) (base t)
  rw [← near_act hc hg]
  exact ⟨fun h => h.right hw.2.symm, fun h => h.right hw.2⟩

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.mark_act_null {p : Slope} {t : TorusAngles}
    {c : Configuration DiskBundle} (hc : Bundle.SmoothConfig 1 0 c)
    {g : DiskBundle → SpinGaugeGroup} (hg : Bundle.Gauge 1 1 1 g) (hn : HomotopicToOne g) :
    MarkedConfiguration p t (Bundle.act 1 1 g c) ↔ MarkedConfiguration p t c := by
  apply mark_act_iff hc hg
  rw [(windingPair_eq_one_iff (hg.of_le zero_le)).mpr hn]
  exact ⟨map_one _, by rw [one_mul]⟩

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.isConj_of_mark {p : Slope} {t u : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) (hu : DiagonalTorus.gauge u.diag ^ p.multiplicity = GaugeGroup.z)
    {c : Configuration DiskBundle} (hc : Bundle.SmoothConfig 1 0 c)
    {g : DiskBundle → SpinGaugeGroup} (hg : Bundle.Gauge 1 1 1 g)
    (hm : MarkedConfiguration p t c) (hm' : MarkedConfiguration p u (Bundle.act 1 1 g c)) :
    IsConj (DiagonalTorus.gauge t.diag) (DiagonalTorus.gauge u.diag) := by
  have h := pairProjection.map_isConj (conj_of_two ht hu hc hg hm hm')
  rw [map_mul, windingPair_ker hg, one_mul, coverProjection_base, coverProjection_base] at h
  exact (conj_prod.mp h).1

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.mark_cover {idx : ℕ}
    {c : Configuration DiskBundle} (hc : Bundle.SmoothConfig 1 0 c)
    (hw : holonomyPair c ∈ window (.new idx)) :
    ∃ t ∈ labelsNew idx, ∃ g : DiskBundle → SpinGaugeGroup,
      Bundle.Gauge 1 1 ⊤ g ∧ MarkedConfiguration (.new idx) t (Bundle.act 1 1 g c) := by
  rw [← coverProjection_liftedHolonomy hc] at hw
  -- x gives a nearby class; downstairs it matches a label t.
  obtain ⟨x, hx, hn⟩ := near_of_window hw
  obtain ⟨t, ht, h⟩ := labelsNew_complete idx _ hx.1
  have hcj : IsConj (pairProjection (base t)) (pairProjection x) := by
    rw [coverProjection_base]
    exact conj_prod.mpr ⟨h.symm, by rw [hx.2]⟩
  -- Find the discrepancy with that marking upstairs (deck shift w).
  obtain ⟨k, hk⟩ := isConj_iff.mp hcj
  obtain ⟨h, rfl⟩ := pairProjection_surjective k
  let w := h * base t * h⁻¹ * x⁻¹
  have hw : pairProjection w = 1 := by
    unfold w
    rw [map_mul, map_mul, map_mul, map_inv, hk, map_inv, mul_inv_cancel]
  -- Realize the shift.
  obtain ⟨g, hg, eg⟩ := windingPair_range hw
  refine ⟨t, ht, g, hg, ?_⟩
  apply ((near_act hc (hg.of_le le_top)).mpr hn).right
  rw [eg]
  exact (isConj_iff.mpr ⟨h, by unfold w; rw [inv_mul_cancel_right]⟩).symm

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.mark_open {p : Slope} {t : TorusAngles}
    {T : Type} [TopologicalSpace T] {c : Param T → Configuration DiskBundle} {i : Param T} {n : ℕ∞}
    (h : ∀ x, Bundle.ConfigFamilyAt 1 n c i x)
    (hm : MarkedConfiguration p t (c i)) :
    ∀ᶠ j in 𝓝 i, MarkedConfiguration p t (c j) :=
  (continuousAt_liftedHolonomy h).tendsto.eventually (Near.eventually hm)

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.mark_eventually {p : Slope} {t : TorusAngles}
    {I : Type} {l : Filter I} {c : I → Configuration DiskBundle} {d : Configuration DiskBundle} {n : ℕ∞}
    (h : ∀ x, Bundle.ConfigFamilyAt 1 n (FilterLimit.extend c d) (.limitPoint : FilterLimit l) x)
    (hm : MarkedConfiguration p t d) :
    ∀ᶠ i in l, MarkedConfiguration p t (c i) :=
  (tendsto_liftedHolonomy h).eventually (Near.eventually hm)

/-! ## Convergence modulo gauge -/

theorem smoothConfig_zero_of_top {c : Configuration DiskBundle} (hc : Bundle.SmoothConfig 1 ⊤ c) : Bundle.SmoothConfig 1 0 c := fun x =>
  ⟨Bundle.SmoothSectionWithin.of_le (hc x).1 le_top, Bundle.SmoothSectionWithin.of_le (hc x).2 le_top⟩

/-- When the limit after gauge has holonomy pair in the window,
`near_shift_limit` on the lifted holonomies implies that even
the windings of the gauges are eventually constant. The limit
matches the class shifted by that winding. -/
theorem mark_limit {p : Slope} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    {I : Type} (U : Ultrafilter I)
    {c : I → Configuration DiskBundle} {g : I → DiskBundle → SpinGaugeGroup}
    (h : ∀ᶠ i in (U : Filter I),
      Bundle.SmoothConfig 1 ⊤ (c i) ∧ MarkedConfiguration p t (c i) ∧ Bundle.Gauge 1 1 ⊤ (g i))
    {d : Configuration DiskBundle} (hd : Bundle.SmoothConfig 1 ⊤ d)
    (hconv : ∀ x, Bundle.ConfigFamilyAt 1 ⊤
      (FilterLimit.extend (fun i => Bundle.act 1 1 (g i) (c i)) d) (.limitPoint : FilterLimit (U : Filter I)) x)
    (hw : holonomyPair d ∈ window p) :
    ∃ v, pairProjection v = 1 ∧ Near (separationRadius p) (liftedHolonomy d) (v * base t) ∧
      ∀ᶠ i in (U : Filter I), windingPair (g i) = v := by
  rw [← coverProjection_liftedHolonomy (smoothConfig_zero_of_top hd)] at hw
  apply near_shift_limit ht U _ _ _ (tendsto_liftedHolonomy hconv) hw
  filter_upwards [h] with i ⟨hc, hm, hg⟩
  exact ⟨windingPair_ker hg, (near_act (smoothConfig_zero_of_top hc) (hg.of_le le_top)).mpr hm⟩

theorem _root_.OAI.Yamabe.TorusCap.Marking.Label.mark_compact {p : Slope} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    {I : Type} (U : Ultrafilter I)
    {c : I → Configuration DiskBundle} {g : I → DiskBundle → SpinGaugeGroup}
    (h : ∀ᶠ i in (U : Filter I),
      Bundle.SmoothConfig 1 ⊤ (c i) ∧ MarkedConfiguration p t (c i) ∧ Bundle.Gauge 1 1 ⊤ (g i))
    {d : Configuration DiskBundle} (hd : Bundle.SmoothConfig 1 ⊤ d)
    (hconv : ∀ x, Bundle.ConfigFamilyAt 1 ⊤
      (FilterLimit.extend (fun i => Bundle.act 1 1 (g i) (c i)) d) (.limitPoint : FilterLimit (U : Filter I)) x)
    (hw : holonomyPair d ∈ window p) :
    ∀ᶠ i in (U : Filter I),
      MarkedConfiguration p t (Bundle.act 1 1 (g i)⁻¹ d) ∧
      ∀ᶠ j in (U : Filter I), HomotopicToOne ((g i)⁻¹ * g j) := by
  obtain ⟨v, -, hn, ev⟩ := mark_limit ht U h hd hconv hw
  filter_upwards [h, ev] with i ⟨_, _, hg⟩ he
  -- Adjust by this inverse gauge with winding v⁻¹.
  have hiGauge : Bundle.Gauge 1 1 ⊤ (g i)⁻¹ := hg.inv
  have hi := windingPair_inv (hg.of_le le_top)
  rw [he] at hi
  constructor
  · have hm := (near_act (smoothConfig_zero_of_top hd) (hiGauge.of_le le_top)).mpr hn
    rw [hi, inv_mul_cancel_left] at hm
    exact hm
  · filter_upwards [h, ev] with j ⟨_, _, hg'⟩ he'
    apply null_mul hiGauge hg'
    rw [hi, he', inv_mul_cancel]

end Yamabe.TorusCap.Marking.Label

end

end

end OAI

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ChordRegularity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceMeasures
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MeasureComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree

/-!
# Local change of cost

Inserting replacements in a chart; for *Arithmetic estimates* §C.9.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

section Stitch

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    {X : Type u} [MetricSpace X] {U K : Set ℂ} {t : Tile S}

def AgreesOnChart (t : Tile S) (K : Set ℂ) (f : ℂ → X) (F : S → X) : Prop :=
  ∀ z ∈ K, F ∘ t =ᶠ[𝓝 z] f

lemma stitch (hu : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) (ht : K ⊆ t.source)
    {f g : ℂ → X} (hg : LocallyLipschitzOn U g) (e : EqOn g f (U \ K))
    {F : S → X} (hl : Lip F) (hm : AgreesOnChart t K f F) :
    ∃ G, Lip G ∧ EqOn G F (t '' K)ᶜ ∧ AgreesOnChart t K g G := by
  classical
  let G := (t '' K).piecewise (g ∘ t.symm) F
  have outside : EqOn G F (t '' K)ᶜ := fun _ hx => ite_eq_right hx
  have near : AgreesOnChart t K g G := by
    intro z hz
    filter_upwards [hm z hz, t.open_source.mem_nhds (ht hz), hu.mem_nhds (hs hz)] with w ew hw wu
    simp only [G, piecewise, Function.comp_apply, t.left_inv hw]
    split
    · rfl
    · rename_i off
      exact ew.trans (e ⟨wu, fun h => off (mem_image_of_mem _ h)⟩).symm
  refine ⟨G, ?_, outside, near⟩
  intro c z hz

  rw [c.open_source.nhdsWithin_eq hz]
  by_cases h : c z ∈ t '' K
  · obtain ⟨w, hw, ew⟩ := h
    have hx : c z ∈ t.target := ew ▸ t.map_source (ht hw)
    obtain ⟨L, V, n, a⟩ := hg (hs hw)
    rw [hu.nhdsWithin_eq (hs hw)] at n
    simp_rw [← holderOnWith_one]
    refine hold_of_tile t (c.hol hz) hx (K := L) (a := V ∩ {y | (G ∘ t) y = g y}) ?_ ?_
    · rw [← ew, t.left_inv (ht hw)]
      exact inter_mem n (near w hw)
    · rintro x ⟨vx, (ex : (G ∘ t) x = _)⟩ y ⟨vy, (ey : (G ∘ t) y = _)⟩
      rw [ex, ey]
      exact a.holderOnWith x vx y vy
  · have nk := (hk.image_of_continuousOn (t.continuousOn.mono ht)).isClosed
    obtain ⟨L, V, n, a⟩ := hl.exists_local c hz
    refine ⟨L, _, inter_mem n ((c.continuousAt hz) (nk.isOpen_compl.mem_nhds h)), ?_⟩
    rintro x ⟨vx,cx⟩ y ⟨vy,cy⟩
    rw [Function.comp_apply, Function.comp_apply, outside cx, outside cy]
    exact a vx vy

lemma plug [Space X] {A : Type*} [MetricSpace A] [ProperSpace A] {U K : Set A}
    (a : X) (op : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    {f : A → X} (hf : LocallyLipschitzOn U f) :
    ∃ g, LocallyLipschitz g ∧ (∀ x ∈ K, g =ᶠ[𝓝 x] f) ∧
      ∃ D, IsCompact D ∧ K ⊆ D ∧ D ⊆ U ∧ EqOn g (fun _ => a) Dᶜ := by
  obtain ⟨L, hl, kl, sl⟩ := exists_compact_between hk op hs
  obtain ⟨r, hr, cr⟩ := hl.exists_cthickening_subset_open op sl
  let i := thickenedIndicator hr L
  let b (z : A) : I := ⟨i z, (i z).coe_nonneg, thickenedIndicator_le_one hr L z⟩
  have hb : LipschitzWith r.toNNReal⁻¹ b := lipschitzWith_thickenedIndicator hr L
  let g (z : A) := chord a (f z) (b z)
  have hg : LocallyLipschitzOn U g :=
    chord_local (LocallyLipschitz.const a).locallyLipschitzOn hf hb.locallyLipschitz.locallyLipschitzOn
  have out : EqOn g (fun _ => a) (cthickening r L)ᶜ := by
    intro z hz
    have e : b z = 0 := Subtype.ext (congrArg NNReal.toReal
      (thickenedIndicator_zero hr L (fun h => hz (thickening_subset_cthickening _ _ h))))
    simp [g, e]
  refine ⟨g, ?_, ?_, _, hl.cthickening,
    kl.trans (interior_subset.trans (self_subset_cthickening _)), cr, out⟩
  · intro x
    by_cases h : x ∈ U
    · rw [← op.nhdsWithin_eq h]
      exact hg h
    · have n := hl.cthickening (r := r) |>.isClosed.isOpen_compl.mem_nhds
        (show x ∈ _ from fun hh => h (cr hh))
      exact ⟨0, _, n, fun _ hy _ hz => by rw [out hy,out hz]; simp⟩
  intro z hz
  filter_upwards [mem_interior_iff_mem_nhds.mp (kl hz)] with y hy
  have e : b y = 1 := Subtype.ext (congrArg NNReal.toReal (thickenedIndicator_one hr L hy))
  simp [g, e]

lemma prolong [Space X] [Nonempty X]
    (hu : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) (ht : K ⊆ t.source)
    {f : ℂ → X} (hf : LocallyLipschitzOn U f) :
    ∃ F, Lip F ∧ AgreesOnChart t K f F := by
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨g,hg,e,D,hl,kd,cr,out⟩ := plug a (hu.inter t.open_source) hk
    (subset_inter hs ht) (hf.mono inter_subset_left)
  obtain ⟨G,lip,_,m⟩ := stitch hu hl (cr.trans inter_subset_left)
    (t := t) (cr.trans inter_subset_right) hg.locallyLipschitzOn
    (out.mono inter_subset_right) (.frozen a) (fun _ _ => .rfl)
  exact ⟨G,lip,fun z hz => (m z (kd hz)).trans (e z hz)⟩

end Stitch

variable {X : Type u} [MetricSpace X] [MeshCosts.CuspComparison.{u}] {B : Form X}

/-- Agreement of densities on a neat chart region with fields agreeing as germs. -/
lemma resonance_density (hB : B.Local)
    {U K : Set ℂ} (hu : IsOpen U) (hs : K ⊆ U)
    {f g : ℂ → X} (hf : LocallyLipschitzOn U f)
    (e : ∀ z ∈ K, g =ᶠ[𝓝 z] f) :
    B.cost g =ᵐ[volume.restrict K] B.cost f := by
  let V := U ∩ interior {z | g z = f z}
  have op : IsOpen V := hu.inter isOpen_interior
  have eq : EqOn g f V := fun z hz => show z ∈ {z | g z = f z} from interior_subset hz.2
  have kv : K ⊆ V := fun _ hz => ⟨hs hz, mem_interior_iff_mem_nhds.mpr (e _ hz)⟩
  refine ae_mono (Measure.restrict_mono kv le_rfl) ?_
  filter_upwards [ae_restrict_mem op.measurableSet,
    MeshCosts.beta_germ hB op (hf.mono inter_subset_left) eq] with z hz ez
  unfold Form.cost dirichlet
  rw [MeshCosts.CuspComparison.germ (eq.eventuallyEq_of_mem (op.mem_nhds hz)), ez]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [Space X] [Nonempty X] [CompleteSpace X] [MeshCosts.Wash.{u}]

section Borel
variable [MeasurableSpace S] [BorelSpace S]

lemma resonance_bill (hB : B.Local)
    {F G : S → X} (hF : Lip F) (hG : Lip G) {K : Set S} (mK : MeasurableSet K)
    (e : ∀ z ∈ K, G =ᶠ[𝓝 z] F) :
    (B.bill id G).restrict K = (B.bill id F).restrict K := by
  have b := MeshCosts.Wash.bills hB
  have patch (t : Tile S) (s : Set ℂ) (ms : MeasurableSet s) (sub : s ⊆ t.source) :
      (B.bill id G).restrict K (t '' s) = (B.bill id F).restrict K (t '' s) := by
    -- As in PeriodBounds.SurfaceMetric.MeasureComparison
    have m : MeasurableSet (s ∩ t ⁻¹' K) := by
      rw [← Subtype.image_preimage_val]
      exact (MeasurableEmbedding.subtype_coe ms).measurableSet_image'
        ((t.continuousOn.mono sub).domRestrict.measurable mK)
    have d := inter_subset_left (t := t ⁻¹' K) |>.trans sub
    have i := t.injOn.mono d
    rw [Measure.restrict_apply' mK, Measure.restrict_apply' mK, ← image_inter_preimage]

    refine ((b.hasPasteId hG).1 t _ d m i).trans ((lintegral_congr_ae ?_).trans
      ((b.hasPasteId hF).1 t _ d m i).symm)
    exact (resonance_density hB t.open_source d (hF t) (g := G ∘ t)
      fun _ hz => (e _ hz.2).comp_tendsto (t.continuousAt (d hz))).fun_comp ENNReal.ofReal
  apply le_antisymm
  · exact measure_le_patches (fun z => ⟨(Tile.here z).toOpenPartialHomeomorph, Tile.mem_here z,
      fun s m d => (patch (Tile.here z) s m d).le⟩)
  · exact measure_le_patches (fun z => ⟨(Tile.here z).toOpenPartialHomeomorph, Tile.mem_here z,
      fun s m d => (patch (Tile.here z) s m d).ge⟩)

lemma AgreesOnChart.real_image (hB : B.Local) {t : Tile S}
    {K : Set ℂ} (mK : MeasurableSet K) (sub : K ⊆ t.source)
    {F : S → X} {f : ℂ → X} (hm : AgreesOnChart t K f F) (hF : Lip F) :
    (B.bill id F).real (t '' K) = ∫ z in K, B.cost f z := by
  have b := MeshCosts.Wash.bills hB
  have eq := resonance_density hB t.open_source sub (hF t) (g := f) (fun z hz => (hm z hz).symm)
  rw [Measure.real, integral_congr_ae eq]
  rw [integral_eq_lintegral_of_nonneg_ae]
  · exact congrArg _ ((b.hasPasteId hF).1 t _ sub mK (t.injOn.mono sub))
  · exact ae_mono (Measure.restrict_mono sub le_rfl)
      ((b.range t.open_source (hF t)).mono fun _ h => h.1)
  · exact ((b.measurable t.open_source (hF t)).mono_measure
      (Measure.restrict_mono sub le_rfl)).aestronglyMeasurable

end Borel

variable [CompactSpace S] [WSpace X] {F G : S → X}

theorem tally_diff (hB : B.Valid)
    (hF : Lip F) (hG : Lip G) {t : Tile S} {K : Set ℂ}
    (hk : IsCompact K) (sub : K ⊆ t.source)
    {f g : ℂ → X} (hf : AgreesOnChart t K f F) (hg : AgreesOnChart t K g G)
    (e : EqOn G F (t '' K)ᶜ) :
    due G - due F = diff B K f g := by
  borelize S
  have b := MeshCosts.Wash.bills hB.toLocal
  have cl := (hk.image_of_continuousOn (t.continuousOn.mono sub)).isClosed
  have ex := resonance_bill hB.toLocal hF hG cl.measurableSet.compl
    (fun _ hx => e.eventuallyEq_of_mem (cl.isOpen_compl.mem_nhds hx))
  have eq : (B.bill id G).real (t '' K)ᶜ = (B.bill id F).real (t '' K)ᶜ := by
    rw [Measure.real, ← Measure.restrict_apply_self, ex, Measure.restrict_apply_self, Measure.real]
  have split (Z : S → X) (h : Lip Z) :
      due Z = (B.bill id Z).real (t '' K) + (B.bill id Z).real (t '' K)ᶜ := by
    have := (b.hasPasteId h).2
    rw [measureReal_add_measureReal_compl cl.measurableSet, Measure.real, hB.closed Z h, due]
  rw [split G hG, split F hF, eq, add_sub_add_right_eq_sub,
    hf.real_image hB.toLocal hk.measurableSet sub hF,
    hg.real_image hB.toLocal hk.measurableSet sub hG, diff]

theorem Echo.of_prerequisites : Echo.{u} where
  tile K _ := ⟨OnePoint ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    Sail.land, by simp⟩
  extend hu hk hs t ht _ hf := prolong hu hk hs ht hf
  replace hu hk hs t ht _ _ _ hg e _ hl hm := by
    obtain ⟨G, lip, out, m⟩ := stitch hu hk hs ht hg e hl hm
    exact ⟨G, lip, out, m, fun _ hB => tally_diff hB hl lip hk ht hm m out⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery

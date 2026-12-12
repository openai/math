module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ScalarPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LipschitzFields

/-!
# Symmetric comparison and minimality in charts
For *Arithmetic estimates* §C.9.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

class ChartMinimality : Prop where
  pair
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {f g : S → X} (hf : Lip f) (hg : Lip g) {t : S → I} (ht : Lip t) :
    due (meet f g t) - due f + (due (meet g f t) - due g) ≤
      (due (signed f g t) - due (gap f g)) / 2
  minimal
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {f g : S → X} (hf : Lip f) (hg : Lip g) (h : Revision f g) :
    due (gap f g) ≤ due g - due f

theorem ChartMinimality.of_prerequisites [Stock] [Fresh]
    [ExistenceOfSamples.{u}] [ExistenceOfSamples.{0}] [Charge.{u}] [Charge.{0}] [FluxComparison.{u}]
    [Rest.{u}] [Spring.{0,0}]
    [MeshCosts.Tablet.{u}] [MeshCosts.Tablet.{0}] [MeshCosts.Wash.{u}] [MeshCosts.Wash.{0}] :
    ChartMinimality.{u} where
  pair hf hg t ht := by
    let := Fresh.pure
    have h := coupled.{u} (t := t) (priced.{u} hf) (priced.{u} hg) (priced.{u} (meet_lip hf hg ht))
      (priced.{u} (meet_lip hg hf ht)) (priced (gap_lip hf hg)) (priced (signed_lip hf hg ht))
    exact le_trans (le_of_eq (by abel)) h
  minimal hf hg h := by
    let := Fresh.pure
    exact minimum.{u} (fun t => priced.{u} (meet_lip hf hg (.frozen t)))
      (fun t => priced (gap_lip hf (meet_lip hf hg (.frozen t)))) h

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {X : Type u} [MetricSpace X]
    {c : Tile S} {K : Set ℂ}
    {f g : ℂ → X} {F G : S → X} {t : ℂ → I} {T : S → I}

lemma reson_gap (hf : AgreesOnChart c K f F) (hg : AgreesOnChart c K g G) :
    AgreesOnChart c K (gap f g) (gap F G) := by
  intro z hz
  filter_upwards [hf z hz, hg z hz] with w (ef : F _ = _) (eg : G _ = _)
  simp [gap, ef, eg]

lemma reson_signed (hf : AgreesOnChart c K f F) (hg : AgreesOnChart c K g G) (ht : AgreesOnChart c K t T) :
    AgreesOnChart c K (signed f g t) (signed F G T) := by
  intro z hz
  filter_upwards [reson_gap hf hg z hz, ht z hz] with w (e : gap F G _ = _) (et : T _ = _)
  simp [signed, e, et]

lemma reson_meet [Space X]
    (hf : AgreesOnChart c K f F) (hg : AgreesOnChart c K g G) (ht : AgreesOnChart c K t T) :
    AgreesOnChart c K (meet f g t) (meet F G T) := by
  intro z hz
  filter_upwards [hf z hz, hg z hz, ht z hz] with w (ef : F _ = _) (eg : G _ = _) (et : T _ = _)
  simp [meet, ef, eg, et]

lemma reson_liquid [WSpace X] [DiskSpace X]
    (hf : AgreesOnChart c K f F) {U : Set ℂ} (hu : IsOpen U) (hs : K ⊆ U) (d : K ⊆ c.source)
    (hw : WHolo f U) :
    ∃ V, IsOpen V ∧ c '' K ⊆ V ∧ WeakHarmonic F V := by
  let A := U ∩ c.source ∩ interior {z | F (c z) = f z}
  have ad : A ⊆ c.source := fun _ hz => hz.1.2
  have ka : K ⊆ A := fun _ hz => ⟨⟨hs hz, d hz⟩, mem_interior_iff_mem_nhds.mpr (hf _ hz)⟩
  refine ⟨c '' A, c.isOpen_image_of_subset_source ((hu.inter c.open_source).inter isOpen_interior)
    ad, image_mono ka, ?_⟩
  have q : WeakHarmonic (f ∘ c.symm) (c '' A) := by
    apply (weakHarmonic_iff_wHolo.mpr hw).comp_hol
    · rintro _ ⟨z,hz,rfl⟩
      exact c.hol_symm (c.map_source (ad hz))
    · rintro _ ⟨z,hz,rfl⟩
      rw [c.left_inv (ad hz)]
      exact hz.1.1
  apply q.congr
  rintro _ ⟨z,hz,rfl⟩
  rw [Function.comp_apply, c.left_inv (ad hz)]
  exact show z ∈ {z | F (c z) = f z} from interior_subset hz.2

end

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    [ChartMinimality.{u}] [ScalarPrimitive] [Echo.{u}] [MeshCosts.CuspComparison.{u}] [MeshCosts.CuspComparison.{0}]
    [MeshCosts.Wash.{u}] [MeshCosts.Wash.{0}]
    {U K : Set ℂ}

theorem pair_chart (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    {B C : Form X} (hB : B.Valid) (hC : C.Valid) {f g : ℂ → X}
    (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
    {t : ℂ → I} (ht : LocallyLipschitzOn U t) (hz : ∀ z ∈ U \ K, t z = 0) :
    diff B K f (meet f g t) + diff C K g (meet g f t) ≤
      (energy 1 (signed f g t) K - energy 1 (gap f g) K) / 2 := by
  obtain ⟨S,τ,charts,hsurf,hcomp,c,d⟩ := Echo.tile K hk
  obtain ⟨F,hF,eF⟩ := prolong hu hk hs d hf
  obtain ⟨G,hG,eG⟩ := prolong hu hk hs d hg
  obtain ⟨T,hT,out,eT⟩ := stitch hu hk hs d ht (f := fun _ => 0) (fun _ h => hz _ h)
    (.frozen 0) (fun _ _ => .rfl)
  change ∀ ⦃x⦄, x ∈ (c '' K)ᶜ → T x = 0 at out

  have a := tally_diff.{u} hB hF (meet_lip hF hG hT) hk d eF (reson_meet eF eG eT)
    (fun _ hx => by simp [meet, out hx])
  have b := tally_diff.{u} hC hG (meet_lip hG hF hT) hk d eG (reson_meet eG eF eT)
    (fun _ hx => by simp [meet, out hx])
  have e := tally_diff.{0} ScalarPrimitive.valid (gap_lip hF hG) (signed_lip hF hG hT) hk d
    (reson_gap eF eG) (reson_signed eF eG eT)
    (fun _ hx => by simp [signed, out hx])
  rw [diff, blank_cost] at e
  rw [← a, ← b, energy, energy, ← e]
  exact ChartMinimality.pair hF hG hT

theorem minimal_chart (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    {B : Form X} (hB : B.Valid) {f g : ℂ → X}
    (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
    (hw : WHolo f U) (h : EqOn g f (U \ K)) :
    energy 1 (gap f g) K ≤ diff B K f g := by
  obtain ⟨S,τ,charts,hsurf,hcomp,c,d⟩ := Echo.tile K hk
  obtain ⟨F,hF,eF⟩ := prolong hu hk hs d hf
  obtain ⟨G,hG,out,eG⟩ := stitch hu hk hs d hg h hF eF
  obtain ⟨V,op,sub,w⟩ := reson_liquid eF hu hs d hw
  rw [← tally_diff.{u} hB hF hG hk d eF eG out]
  refine le_trans ?_ (ChartMinimality.minimal hF hG
    ⟨V, _, op, hk.image_of_continuousOn (c.continuousOn.mono d), sub, w, out⟩)
  borelize S
  have hd := gap_lip hF hG
  have := ((MeshCosts.Wash.bills blank_local).hasPasteId hd).2
  have e := AgreesOnChart.real_image.{0} blank_local hk.measurableSet d (reson_gap eF eG) hd
  rw [blank_cost] at e
  rw [energy, ← e, due_real hd, ← blank_bill]
  exact measureReal_mono (subset_univ _)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery

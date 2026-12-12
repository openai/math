module

public import OAI.Yamabe.LowerBound.ArcBand
public import OAI.Yamabe.LowerBound.CornerCollapse
public import OAI.Yamabe.LowerBound.ScalarCost
public import OAI.Yamabe.Surgery.ArcTorus.Manifold
import OAI.Yamabe.LowerBound.SurgeryExtension
import OAI.Yamabe.MetricCollapse.Pullback
import OAI.Yamabe.MetricCollapse.LocalDecomposition
import OAI.Yamabe.LowerBound.CornerProjection
import OAI.Yamabe.Manifolds.Gram.Trace
import OAI.Yamabe.Manifolds.PartitionOfUnity

/-!
Transfer the scalar curvature bound across the arc twist while preserving collapse near the
exceptional corner.
-/

namespace OAI

noncomputable section

open Filter Set Topology

namespace Yamabe.LowerBound

open MetricCollapse Surgery Surgery.ArcTorus Manifolds
open scoped Yamabe.NormedInstances

namespace ArcExtension

/-! ## The chart and cut -/

def newTube : ArcTorus.Coord → arcFilling := operation.mark ∘ tube ∘ MeridianTwist.twist radius
def chart : CornerCoordinates → arcFilling := newTube ∘ cornerProjection

lemma localDiffeomorphismAt_newTube {z} (hz : z ∈ zone) : LocalDiffeomorphismAt ⊤ newTube z :=
    operation.isMarking.new_localDiffeomorphismAt z hz

lemma chart_localDiffeomorphismAt {x} (hx : cornerProjection x ∈ zone) :
    LocalDiffeomorphismAt ⊤ chart x :=
  (localDiffeomorphismAt_newTube hx).comp (localDiffeomorphismAt_cornerProjection x)

lemma injOn_newTube : InjOn newTube zone := by
  have h := MeridianTwist.twist_bij radius
  exact operation.mark.injective.injOn.comp
    (tube_spec.injective.comp h.injOn h.mapsTo) (mapsTo_image _ _)

def halfBelt : Set ArcTorus.Coord := closedTubeDomain (radius / 2)
lemma halfBelt_subset_zone : halfBelt ⊆ zone := closedTubeDomain_subset (half_lt_self tube_spec.pos)

/-- Momenta. -/
def momentum (z : ArcTorus.Coord) := (z.1.1, z.2.1)
def momentumProjection : CornerCoordinates → ℝ × ℝ := momentum ∘ cornerProjection

abbrev verticalSubspace : Submodule ℝ CornerCoordinates := Submodule.prod ⊥ angularSubspace

/-- Band on the momentum plane. -/
def band (u : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < radius / 2 ∧ p.2 ∈ Ioo u (2 * u)}

/-- Cut segment on the momentum plane. -/
def slit (v : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ radius / 16 ∧ p.2 = v}

/-- A cut through the band of active collapse. -/
structure Cut (s : FamilyField blockManifold) where
  u : ℝ
  pos : 0 < u
  small : 2 * u < radius / 4
  collapse_on_band (x : CornerCoordinates) (hx : momentumProjection x ∈ band u) :
    LocalDecomposition verticalSubspace (s.pull (tube ∘ cornerProjection)) x True
  v : ℝ
  in_band : v ∈ Ioo u (2 * u)
  j : arcFilling ≃ blockManifold
  inside (z : ArcTorus.Coord) (hz : z ∈ zone) :
    j (newTube z) = tube (MeridianTwist.jump radius v z)
  outside (x : blockManifold) (hx : x ∉ tube '' halfBelt) : j (operation.mark x) = x

variable {s : FamilyField blockManifold}

lemma exists_cut (ha : CollapsesOnArc s) : Nonempty (Cut s) := by
  obtain ⟨u, hu, hu', hot⟩ := ha
  obtain ⟨v, hv, hv'⟩ := exists_between (show u < 2 * u by linarith)
  obtain ⟨i, hi, he⟩ := MeridianTwist.match_jump tube_spec.pos
    ⟨hu.trans hv, by linarith⟩ tube_spec.injective operation.mark
  exact ⟨⟨u, hu, hu', fun x hx => hot x hx.1 hx.2.1 hx.2.2, v, ⟨hv, hv'⟩, i.symm,
    fun z hz => i.symm_apply_eq.mpr (hi z hz).symm,
    fun x hx => i.symm_apply_eq.mpr (he x hx).symm⟩⟩

lemma smoothAt_momentumProjection (x) : SmoothAt ⊤ momentumProjection x := SmoothAt.of_contDiff (by
  change ContDiff _ _ (fun z : CornerCoordinates => (z.1.1, z.2.1))
  fun_prop)

lemma constantAlong_momentumProjection (x) : ConstantAlong verticalSubspace momentumProjection x := by
  refine Eventually.of_forall fun ⟨y, z⟩ hz => ?_
  have h₁ : z.1 = y.1 := sub_eq_zero.mp hz.1
  have h₂ : z.2.1 = y.2.1 := sub_eq_zero.mp hz.2
  have h₁' := congrArg Prod.fst h₁
  exact Prod.ext h₁' h₂

lemma band_open (u) : IsOpen (band u) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_Ioo.preimage continuous_snd)

lemma slit_closed (v) : IsClosed (slit v) :=
  (isClosed_le continuous_fst.abs continuous_const).inter
    (isClosed_eq continuous_snd continuous_const)

namespace Cut

variable (c : Cut s)

/-- Bad set of the cut identification. -/
def cutImage : Set arcFilling := chart '' (momentumProjection ⁻¹' slit c.v)

/-- SurgeryExtension region in chart. -/
def bandPreimage : Set CornerCoordinates := momentumProjection ⁻¹' band c.u

lemma slit_sub : slit c.v ⊆ band c.u := fun _ h =>
  ⟨h.1.trans_lt (by linarith [tube_spec.pos]), h.2.symm ▸ c.in_band⟩

lemma cover : c.cutImage ⊆ chart '' c.bandPreimage :=
  image_mono (preimage_mono c.slit_sub)

lemma preimage_subset_halfBelt : momentum ⁻¹' band c.u ⊆ halfBelt := by
  rintro z ⟨h, h₁, h₂⟩
  refine ⟨h.le, ?_⟩
  change |(momentum z).2| ≤ _
  rw [abs_of_pos (c.pos.trans h₁)]
  exact h₂.le.trans (by linarith [c.pos, c.small])

lemma projection_mem_zone {x} (hx : x ∈ c.bandPreimage) : cornerProjection x ∈ zone :=
    halfBelt_subset_zone (c.preimage_subset_halfBelt hx)

lemma projection_eq_of_chart_eq {x y} (hx : x ∈ c.bandPreimage) (hy : y ∈ c.bandPreimage)
    (he : chart x = chart y) :
    cornerProjection x = cornerProjection y :=
  injOn_newTube (c.projection_mem_zone hx) (c.projection_mem_zone hy) he

/-- Closedness on arcFilling, via compactness in the rolled chart. -/
lemma chart_closed {k} (hk : IsClosed k) (h : k ⊆ band c.u) :
    IsClosed (chart '' (momentumProjection ⁻¹' k)) := by
  have sub := (preimage_mono (f := momentum) h).trans c.preimage_subset_halfBelt
  have hc := (closedTubeDomain_compact _).of_isClosed_subset
    (hk.preimage (continuous_fst.fst.prodMk continuous_snd.fst)) sub
  change IsClosed ((newTube ∘ cornerProjection) '' (cornerProjection ⁻¹' (momentum ⁻¹' k)))
  rw [image_comp, image_preimage_eq _ cornerProjection_surjective]
  exact (hc.image_of_continuousOn fun _ hz =>
    (localDiffeomorphismAt_newTube (halfBelt_subset_zone (sub hz))).continuousAt.continuousWithinAt).isClosed

/-! ## Twisting, locally -/

def shear (z : ℝ × ℝ) := (z.1, z.2 + MeridianTwist.gain radius z.1)

lemma shear_localDiffeomorphismAt (z) : LocalDiffeomorphismAt ⊤ shear z := by
  refine ⟨fun y => (y.1, y.2 - MeridianTwist.gain radius y.1), ?_, ?_, ?_, ?_⟩
  · exact SmoothAt.of_contDiff (contDiff_fst.prodMk
      (contDiff_snd.add ((MeridianTwist.smooth_gain _).comp contDiff_fst)))
  · exact SmoothAt.of_contDiff (contDiff_fst.prodMk
      (contDiff_snd.sub ((MeridianTwist.smooth_gain _).comp contDiff_fst)))
  · exact Eventually.of_forall fun _ => by simp [shear]
  · exact Eventually.of_forall fun _ => by simp [shear]

/-- Local formula for j on the unrolled tube, respecting the verticals
and preserving both momenta. -/
lemma local_form {x} (hx : cornerProjection x ∈ zone) (hw : chart x ∉ c.cutImage) :
    ∃ f : CornerCoordinates → CornerCoordinates, VerticalChange verticalSubspace verticalSubspace f x ∧ momentumProjection (f x) = momentumProjection x ∧
      c.j ∘ chart =ᶠ[𝓝 x] (tube ∘ cornerProjection) ∘ f := by
  have hc := (localDiffeomorphismAt_cornerProjection x).continuousAt
  have hn : ∀ᶠ y in 𝓝 x, cornerProjection y ∈ zone :=
    hc ((tubeDomain_open _).mem_nhds hx)
  by_cases hp : c.v < (cornerProjection x).2.1
  · refine ⟨Prod.map shear id, (VerticalChange.bot (shear_localDiffeomorphismAt x.1)).prodMap .id, rfl, ?_⟩
    filter_upwards [hn, hc.eventually (MeridianTwist.jump_above radius hp)] with y hy he
    -- rolling takes real addition to circle addition
    exact (c.inside _ hy).trans (congrArg tube he)
  · have hd : (cornerProjection x).2.1 < c.v ∨ radius / 16 < |(cornerProjection x).1.1| := by
      rcases (not_lt.mp hp).lt_or_eq with h | h
      · exact .inl h
      exact .inr (lt_of_not_ge fun h' => hw ⟨x, ⟨h', h⟩, rfl⟩)
    refine ⟨id, .id, rfl, ?_⟩
    filter_upwards [hn, hc.eventually (MeridianTwist.jump_trivial tube_spec.pos hd)] with y hy he
    exact (c.inside _ hy).trans (congrArg tube he)

lemma localDiffeomorphismAt_oldTube {x y} (hx : cornerProjection x ∈ zone)
    (h : momentumProjection y = momentumProjection x) :
    LocalDiffeomorphismAt ⊤ (tube ∘ cornerProjection) y := by
  refine (tube_spec.la ?_).comp (localDiffeomorphismAt_cornerProjection y)
  change |(momentumProjection y).1| < radius ∧ |(momentumProjection y).2| < radius
  rw [h]
  exact hx

lemma collapse_on_overlap {x} (hx : x ∈ c.bandPreimage) (hw : chart x ∉ c.cutImage) :
    LocalDecomposition verticalSubspace (s.pull (c.j ∘ chart)) x True := by
  have hz := c.projection_mem_zone hx
  obtain ⟨f, hf, hb, he⟩ := c.local_form hz hw
  exact ((c.collapse_on_band (f x) (by rw [hb]; exact hx)).pull hf).congr
    ((s.pull_eq_eventually he).trans (s.pull_comp_eventually (localDiffeomorphismAt_oldTube hz hb) hf.localDiffeomorphismAt))

/-- Away from the arc tube, j is inverse to the surgery marking. -/
lemma off_tube {x} (hx : x ∉ tube '' zone) :
    LocalInverseAt ⊤ operation.mark c.j x ∧ operation.mark x ∉ chart '' c.bandPreimage := by
  have hn : x ∉ tube '' halfBelt := fun h => hx (image_mono halfBelt_subset_zone h)
  have hc : IsClosed (tube '' halfBelt) :=
    ((closedTubeDomain_compact _).image_of_continuousOn fun _ h =>
      (tube_spec.la (halfBelt_subset_zone h)).continuousAt.continuousWithinAt).isClosed
  have hm := operation.isMarking.mark_localDiffeomorphismAt x
    (fun h => hx (image_mono surgery_good.axis_sub h))
  constructor
  · apply hm.of_left
    filter_upwards [hc.isOpen_compl.mem_nhds hn] with x hx using c.outside x hx
  · rintro ⟨z, hz, he⟩
    exact hx ⟨_, (MeridianTwist.twist_bij _).mapsTo (c.projection_mem_zone hz), operation.mark.injective he⟩

lemma localDiffeomorphismAt_off_cut (y) (hy : y ∉ c.cutImage) : LocalDiffeomorphismAt ⊤ c.j y := by
  obtain ⟨x, rfl⟩ := operation.mark.surjective y
  by_cases hx : x ∈ tube '' zone
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', rfl⟩ := (MeridianTwist.twist_bij _).surjOn hz
    obtain ⟨p, rfl⟩ := cornerProjection_surjective z'
    change LocalDiffeomorphismAt ⊤ c.j (chart p)
    obtain ⟨_, hf, hb, he⟩ := c.local_form hz' hy
    exact LocalDiffeomorphismAt.of_comp_right (((localDiffeomorphismAt_oldTube hz' hb).comp hf.localDiffeomorphismAt).congr he) (chart_localDiffeomorphismAt hz')
  · exact (c.off_tube hx).1.symm.localDiffeomorphismAt

/-! ## SurgeryExtension data -/

/-- SurgeryExtension criterion; the plug model contracts along θ. -/
lemma exists_surgeryExtension : Nonempty
    (SurgeryExtension s c.j c.cutImage chart c.bandPreimage) := by
  -- Cutoff supported inside the band, depending only on momenta.
  obtain ⟨χ, smooth, supp, plateau, bounded⟩ :=
    cutoff ⊤ (slit_closed _) (fun _ h => (band_open _).mem_nhds (c.slit_sub h))
  -- Any fixed Gram will do: deck movements are translations.
  obtain ⟨g, hg⟩ := exists_isGram CornerCoordinates
  refine ⟨{
    closed := c.chart_closed (slit_closed _) c.slit_sub
    localDiffeomorphismAt_off_core := c.localDiffeomorphismAt_off_cut
    injOn_compl := c.j.injective.injOn
    open_o := (band_open _).preimage
      (continuous_iff_continuousAt.mpr fun x => (smoothAt_momentumProjection x).continuousAt)
    localDiffeomorphismAt_chart := fun _ h => chart_localDiffeomorphismAt (c.projection_mem_zone h)
    cover := c.cover
    V := verticalSubspace
    collapse_on_overlap := fun _ => c.collapse_on_overlap
    χ := χ ∘ momentumProjection
    regular_cutoff := fun x _ => ⟨(smooth _).comp (smoothAt_momentumProjection x), (constantAlong_momentumProjection x).postcomp χ⟩
    cutoff_mem_Icc := fun _ _ => bounded _
    cutoff_one_near_core := ?_
    cutoff_support_subset := ?_
    gram := g
    isGram := hg
    d := (0, 0, 1)
    d_mem := ⟨rfl, rfl⟩
    d_ne := fun h => one_ne_zero (α := ℝ)
      (congrArg (fun x : CornerCoordinates => x.2.2) h)
    deck := ?_
  }⟩
  · rintro x hx ⟨y, hy, he⟩
    have hb : momentumProjection x = momentumProjection y := congrArg momentum (c.projection_eq_of_chart_eq hx (c.slit_sub hy) he.symm)
    exact (smoothAt_momentumProjection x).continuousAt.eventually (plateau _ (hb.symm ▸ hy))
  · have hc := c.chart_closed (isClosed_tsupport _) supp
    refine (closure_minimal (image_mono ?_) hc).trans (image_mono (preimage_mono supp))
    exact fun _ h => subset_closure h.2
  · intro x hx y hy he
    have h := c.projection_eq_of_chart_eq hx hy he
    refine ⟨congrArg (χ ∘ momentum) h, ContinuousLinearMap.id ℝ _, rfl, fun _ _ => rfl, ?_⟩
    refine Eventually.of_forall fun w => congrArg newTube ?_
    change cornerProjection w = cornerProjection (y + (w - x))
    rw [cornerProjection_add, ← h, ← cornerProjection_add, add_sub_cancel]

end Cut
end ArcExtension

/-! ## Transfer result -/

/-- Transfer a low-cost collapse through the arc surgery, preserving the
corner heat for a subsequent surgery. -/
public theorem CollapsesOnArc.twist {s : FamilyField blockManifold} (ha : CollapsesOnArc s)
    (hs : HasCostBound s)
    (he : CollapsesAtCorner exceptionalChart s) :
    ∃ t : FamilyField arcFilling, HasCostBound t ∧ CollapsesAtCorner arcFillingChart t := by
  obtain ⟨c⟩ := ArcExtension.exists_cut ha
  obtain ⟨p⟩ := c.exists_surgeryExtension
  obtain ⟨t, ht, agree⟩ := p.exists_family_with_cost_bound hs
  refine ⟨t, ht, ?_⟩
  intro x hx₁ hx₂
  -- At the corner, our marking is inverse to j, so t pulls back to s.
  let f := exceptionalChart.map ∘ cornerProjection
  have hz : cornerProjection x ∈ CornerCoord.box cornerWidth := by
    have hw : 0 < cornerWidth := arcFillingChart.pos
    simp [CornerCoord.box, cornerProjection, hx₁, hx₂, hw]
  obtain ⟨hi, ho⟩ := c.off_tube (x := f x) (exceptional_disjoint hz)
  have hm : t.pull operation.mark =ᶠ[𝓝 (f x)] s :=
    (FamilyField.pull_congr (agree _ ho) hi.localDiffeomorphismAt.continuousAt).trans (s.pull_inv hi)
  -- Thus in unrolled corner coordinates the new shape agrees with the old.
  have hf : LocalDiffeomorphismAt ⊤ f x := (exceptionalChart.la (oldBox hz)).comp (localDiffeomorphismAt_cornerProjection x)
  exact (he x hx₁ hx₂).congr
    ((t.pull_comp_eventually hi.localDiffeomorphismAt hf).trans (FamilyField.pull_congr hm hf.continuousAt))

end Yamabe.LowerBound

end

end OAI

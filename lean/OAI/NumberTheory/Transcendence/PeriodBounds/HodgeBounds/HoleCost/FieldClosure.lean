module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.CostBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.CarryBound
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.EnergyRules
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskStretch

/-!
# Closing up the field

Towards *p-adic Schanuel* L7964 (see `Pour`), here a single-valued field.
Finite radial Dirichlet integral, or bounded range, permits
compactifying while preserving data on any given compact and increasing
total cost by arbitrarily little. Use the weighted-angle swap, and
localize both the change of primitive cost and the radial tail expense.
In particular, no *a priori* pointwise growth bound or global stationarity
is used in the finite radial case. As a first consequence, the total
oriented bill is independent of the primitive chosen.

 Also compare SurfaceMetric.Spray (wick method for
fields subject to polynomial growth control).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Pour

open Set Metric Filter MeasureTheory SurfaceEnergy FieldRecovery OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped ENNReal Topology unitInterval

universe u

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {X : Type u} [MetricSpace X] [Space X]
    (a : Cap S)

lemma locally_fill [Stock] (o : X) {f : S → X} (hf : Lip f)
    {K : Set a.X} (hK : IsCompact K) (sub : K ⊆ range a.ι) :
    ∃ F : a.X → X, Lip F ∧ ∀ x ∈ a.ι ⁻¹' K, F ∘ a.ι =ᶠ[𝓝 x] f := by
  let := reference a.X
  let g := Function.extend a.ι f (fun _ => o)
  have e : g ∘ a.ι = f := funext (a.embed.injective.extend_apply f (fun _ => o))
  have op := a.embed.isOpen_range
  have hg : LocallyLipschitzOn (range a.ι) g := by
    rintro _ ⟨x,rfl⟩
    rw [op.nhdsWithin_eq (mem_range_self x)]
    obtain ⟨t,hz,rfl⟩ := Tile.exists_center x
    obtain ⟨d,ed,hd,_⟩ := t.exists_post a.hol a.embed.isLocalHomeomorph hz
    -- As in FieldRecovery.DigitRing (lip_iff_local)
    have h := (tame a.X).germ (f := g) d hd (α := 1)
    simp only [ed, ← Function.comp_assoc, e, Function.comp_apply, holderOnWith_one] at h
    exact h.mp (hf.exists_local t hz)
  obtain ⟨F,hF,near,_⟩ := plug o op hK sub hg
  refine ⟨_,(tame a.X).lip_iff_local.mpr hF,fun x hx => ?_⟩
  exact ((near _ hx).comp_tendsto a.embed.continuous.continuousAt).trans
    (EventuallyEq.of_eq e)

variable [MeasurableSpace S] [BorelSpace S]
    [CompleteSpace X] [Nonempty X]
    {B : Form X}

section

variable [MeasurableSpace a.X] [BorelSpace a.X]

/-- Computing cap bill on a set of germ agreement. -/
theorem here [MeshCosts.Wash.{u}] [MeshCosts.CuspComparison.{u}] (hb : B.Local)
    {F : a.X → X} (hF : Lip F) {f : S → X} (hf : Lip f)
    {L : Set a.X} (m : MeasurableSet L) (e : ∀ x ∈ a.ι ⁻¹' L, F ∘ a.ι =ᶠ[𝓝 x] f) :
    B.bill id F L = B.bill id f (a.ι ⁻¹' L) := by
  have hl := hF.comp_hol a.hol
  have b := MeshCosts.Wash.bills hb
  have upstairs := (b.hasPasteId hl).1.tints
  have down := (b.hasPasteId hF).1.tints
  have j := a.embed.isLocalHomeomorph
  have pull : (pasteDye B.cost (F ∘ a.ι)).LocalMeasureDensity a.ι (B.bill id F) := by
    -- As in CoverCosts.GlassProof
    apply down.pull j a.hol rfl
    intro c d he _
    exact Eventually.of_forall fun z => by simp [pasteDye, he, Function.comp_assoc]
  have deg : ∀ᵐ y ∂B.bill id F, (a.ι ⁻¹' {y}).encard = 1 := by
    have := down.nullSingleton Function.surjective_id
    filter_upwards [ae_iff.mpr (a.finite.measure_zero (B.bill id F))] with y hy
    obtain ⟨x,rfl⟩ := hy
    rw [show a.ι ⁻¹' {a.ι x} = {x} by ext; exact a.embed.injective.eq_iff, encard_singleton]
  have scale := upstairs.map_degree pull (Homeomorph.refl _).isLocalHomeomorph
    Function.surjective_id j rfl deg
  simp only [ENat.toENNReal_one, one_smul] at scale
  rw [← scale, Measure.map_apply j.continuous.measurable m, ← Measure.restrict_apply_self,
    resonance_bill hb hf hl (m.preimage j.continuous.measurable) e,
    Measure.restrict_apply_self]

end

/-- Bounded range, or finite radial Dirichlet integral about a given point. -/
def Mild (o : X) (f : S → X) : Prop :=
  Bornology.IsBounded (range f) ∨
    power (fun x => dist (f x) o) univ ≠ ∞

variable [WSpace X] [DiskSpace X] [PureSpace X]
    [SurfaceCosts.{u}] [PairedData.{u}] [MeshCosts.Wash.{u}] [MeshCosts.CuspComparison.{u}]

private lemma swap [CompactSpace S]
    (hb : B.Valid)
    {F : S → X} (hF : Lip F) (o : X) {θ : S → ℝ} (ht : Lip θ)
    {L : Set S} (cl : IsClosed L) (off : ∀ x ∈ Lᶜ, θ x = 0) :
    ∃ G, Lip G ∧ (∀ x, θ x = Real.pi / 2 → G x = F x) ∧
      due G ≤ (B.bill id F).real L +
        ∫ x, (dist (F x) o)^2 * 2 ∂power θ := by
  let t : S → I := fun x => ⟨Real.sin (θ x)^2, sq_nonneg _, Real.sin_sq_le_one _⟩
  have s : ∀ x, (t x : ℝ) = Real.sin (θ x)^2 := fun _ => rfl
  let O : S → X := fun _ => o
  have hO : Lip O := .frozen _
  let H := meet F O t
  have hH : Lip H := meet_lip hF hO (tilt_lip ht s)
  refine ⟨meet O F t, meet_lip hO hF (tilt_lip ht s), fun x hx => ?_, ?_⟩
  · have : t x = 1 := Subtype.ext (by simp [s, hx])
    simp [meet, this]
  have out : EqOn H F Lᶜ := by
    intro x hx
    have : t x = 0 := Subtype.ext (by simp [s, off x hx])
    simp [H, meet, this]
  have cut := PairedData.closed.cut hF hO ht s
  change due H + _ - _ - _ ≤ ∫ x, (dist (F x) o)^2 * 2 ∂power θ at cut
  have w := MeshCosts.Wash.bills hb.toLocal
  have e : due O = 0 := by
    rw [due, SurfaceCosts.temper.const, ENNReal.toReal_zero]
  have := (w.hasPasteId hF).2
  -- As in FieldRecovery.Echo, tally_diff
  have split : due F = (B.bill id F).real L + (B.bill id H).real Lᶜ := by
    have eq := resonance_bill hb.toLocal hF hH cl.measurableSet.compl
      (fun _ hx => out.eventuallyEq_of_mem (cl.isOpen_compl.mem_nhds hx))
    have eqL : B.bill id H Lᶜ = B.bill id F Lᶜ := by
      rw [← Measure.restrict_apply_self, eq, Measure.restrict_apply_self]
    rw [Measure.real_def (μ := B.bill id H), eqL, ← Measure.real_def,
      measureReal_add_measureReal_compl cl.measurableSet, Measure.real_def, hb.closed _ hF, due]
  have bd : (B.bill id H).real Lᶜ ≤ due H := by
    have := (w.hasPasteId hH).2
    rw [due, ← hb.closed _ hH]
    exact measureReal_mono (subset_univ _)
  linarith only [cut, e, split, bd]

variable [MeshCosts.Wash.{0}] [MeshCosts.CuspComparison.{0}] [Stock]

include a in
theorem fill (hb : B.Valid)
    {f : S → X} (hf : Lip f) {o : X} (hm : Mild o f)
    {K : Set S} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : a.X → X, Lip G ∧
      (∀ x ∈ K, G ∘ a.ι =ᶠ[𝓝 x] f) ∧
      cost G ≤ B.bill id f univ + ENNReal.ofReal ε := by
  borelize a.X
  let d (x : S) := dist (f x) o
  have hd : Lip d := gap_lip hf (.frozen o)
  have lim : Tendsto (fun R => power d {x | R < d x}) atTop (𝓝 0) := by
    have em : (⋂ R, {x | R < d x}) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => (lt_irrefl (d x)) (mem_iInter.mp hx _)
    rw [← measure_empty (μ := power d), ← em]
    apply tendsto_measure_iInter_atTop
      (fun R => (measurableSet_lt measurable_const hd.continuous.measurable).nullMeasurableSet)
      (fun _ _ le _ gt => lt_of_le_of_lt le gt)
    rcases hm with bd | fin
    · obtain ⟨R,h⟩ := bd.subset_closedBall o
      refine ⟨R, ?_⟩
      rw [eq_empty_iff_forall_notMem.mpr (show ∀ x, x ∉ {x | R < d x} from
        fun x => not_lt.mpr (mem_closedBall.mp (h (mem_range_self x)))), measure_empty]
      simp
    · exact ⟨0, measure_ne_top_of_subset (subset_univ _) fin⟩
  obtain ⟨m,h⟩ := (hK.image hd.continuous).bddAbove
  obtain ⟨R,tail,hR,Rm⟩ :=
    ((lim.eventually (gt_mem_nhds
      (show 0 < ENNReal.ofReal (ε / 64) by positivity))).and
      ((eventually_gt_atTop 0).and (eventually_gt_atTop m))).exists
  obtain ⟨w,hw,wK,wP,ew⟩ := spatial a.finite
    (hK.image a.embed.continuous).isClosed
    (disjoint_compl_right.mono_left (image_subset_range _ _))
    (show 0 < (ε/2) / (128 * R^2) by positivity)
  let L := {x | ¬ w =ᶠ[𝓝 x] 1}
  have cl : IsClosed L := by
    have e : L = (interior {x | w x = 1})ᶜ :=
      Set.ext fun _ => not_congr mem_interior_iff_mem_nhds.symm
    rw [e]
    exact isOpen_interior.isClosed_compl
  obtain ⟨F,hF,near⟩ := locally_fill a o hf cl.isCompact
    (fun x hx => by_contra fun no => hx (wP _ no))
  let D x := dist (F x) o
  have hD : Lip D := gap_lip hF (.frozen o)
  have nde : ∀ x ∈ a.ι ⁻¹' L, D ∘ a.ι =ᶠ[𝓝 x] d :=
    fun x hx => (near x hx).mono fun y e => congrArg (dist · o) e
  let T := L ∩ {x | R < D x}
  have mt : MeasurableSet T :=
    cl.measurableSet.inter (measurableSet_lt measurable_const hD.continuous.measurable)
  have small : (power D).real T ≤ ε / 64 := by
    have e := here a blank_local hD hd mt fun x hx => nde x hx.1
    rw [blank_bill, blank_bill] at e
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      (e.le.trans ((measure_mono ?_).trans tail.le))
    intro x hx
    change R < d x
    rw [← (nde x hx.1).self_of_nhds]
    exact hx.2
  let θ x := bend R (w x) (D x)
  obtain ⟨ht, ch⟩ := charge hR hw hD (fun _ => dist_nonneg) (θ := θ) (fun _ => rfl)
    mt fun x ne hi => ⟨fun e => ne e.self_of_nhds,hi⟩
  have off : ∀ x ∈ Lᶜ, θ x = 0 := by
    intro x hx
    have ww : w =ᶠ[𝓝 x] 1 := not_not.mp hx
    dsimp only [θ]
    rw [ww.self_of_nhds, Pi.one_apply, bend_off]
  obtain ⟨G,hG,eq,costG⟩ := swap hb hF o ht cl off
  refine ⟨G,hG,fun x hx => ?_,?_⟩
  · have w0 : w ∘ a.ι =ᶠ[𝓝 x] 0 :=
      (wK _ (mem_image_of_mem _ hx)).comp_tendsto a.embed.continuous.continuousAt
    have mem : x ∈ a.ι ⁻¹' L :=
      fun e => zero_ne_one (w0.self_of_nhds.symm.trans e.self_of_nhds)
    have low : d x < R := lt_of_le_of_lt (h (mem_image_of_mem _ hx)) Rm
    refine EventuallyEq.trans ?_ (near x mem)
    filter_upwards [w0, nde x mem, hd.continuous.continuousAt.eventually (gt_mem_nhds low)]
      with y wy ey ly
    apply eq (a.ι y)
    change w (a.ι y) = 0 at wy
    change D (a.ι y) = d y at ey
    dsimp only [θ]
    rw [wy, ey, bend_on hR ly.le]
  · have bd : due G ≤ (B.bill id F).real L + ε := by
      refine costG.trans (add_le_add le_rfl (ch.trans ?_))
      rw [le_div_iff₀' (by positivity)] at ew
      linarith only [ew,small]
    have fin := PairedData.closed.finite hG
    have bill := here a hb.toLocal hF hf cl.measurableSet near
    have := (MeshCosts.Wash.bills hb.toLocal |>.hasPasteId hF).2
    have up := ENNReal.ofReal_le_ofReal bd
    rw [due, ENNReal.ofReal_toReal fin, ENNReal.ofReal_add (by positivity) hε.le,
      ofReal_measureReal, bill] at up
    exact up.trans (add_le_add (measure_mono (subset_univ _)) le_rfl)

include a in
theorem independent (hb : B.Valid) {C : Form X} (hc : C.Valid)
    {f : S → X} (hf : Lip f) {o : X} (hm : Mild o f) :
    B.bill id f univ = C.bill id f univ := by
  borelize a.X
  have aux {D E : Form X} (hd : D.Valid) (he : E.Valid) :
      D.bill id f univ ≤ E.bill id f univ := by
    have := ((MeshCosts.Wash.bills hd.toLocal).hasPasteId hf).2
    have := ChartedSpace.locallyCompactSpace ℂ S
    rw [MeasurableSet.univ.measure_eq_iSup_isCompact (D.bill id f)]
    refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK =>
      ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨G,hG,agree,cheap⟩ := fill a he hf hm hK (NNReal.coe_pos.mpr hε)
    have eq := here a hd.toLocal hG hf (hK.image a.embed.continuous).measurableSet
      (by simpa [preimage_image_eq _ a.embed.injective] using agree)
    rw [preimage_image_eq _ a.embed.injective] at eq
    rw [← hd.closed _ hG, ENNReal.ofReal_coe_nnreal] at cheap
    exact eq.ge.trans ((measure_mono (subset_univ _)).trans cheap)
  exact le_antisymm (aux hb hc) (aux hc hb)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Pour

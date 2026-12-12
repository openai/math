module

public import OAI.NumberTheory.Transcendence.PeriodSystems.AffineCharts
public import OAI.Topology.UniversalCover
public import OAI.NumberTheory.Transcendence.Geo.RET.Removal
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.RingTheory.Algebraic.Cardinality
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Analytic geometry of marked bases

A smooth, geometrically connected model acquires a marked base by choosing a
universal cover of its complex points. The cover inherits a complex manifold
structure. The inverse image of every nonempty Zariski open is connected and
dense, and the generic points form a dense connected Gδ set.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open AlgebraicGeometry Set Analytic Filter _root_.Topology
open CategoryTheory hiding IsConnected

variable {K : IntermediateField ℚ ℂ}

namespace MarkedBase

section
variable (E : IntermediateField ℚ ℂ)
variable (S : SchFT E) [Smooth S.π] [GeometricallyConnected S.π]

theorem exists_cover :
    ∃ x : S.pt (complexPoint E), Nonempty (OAI.Topology.UniversalCover x) :=
  have := S.connected_complex_pt (complexPoint E)
  have := CManifold.slc (S.pt (complexPoint E))
  let x := Classical.ofNonempty (α := S.pt (complexPoint E))
  ⟨x, OAI.Topology.exists_universalCover x⟩

variable [FiniteDimensional ℚ E] (h : E ≤ qbar)

/-- Constructor with a chosen marking. -/
def ofCover (quasiProjective : IsQuasiProjective (S.baseChange (Sp.map (fieldInclusion h))).π)
    {x : S.pt (complexPoint E)} (c : OAI.Topology.UniversalCover x) : MarkedBase where
  field := E
  field_le_qbar := h
  model := S
  quasiProjective := quasiProjective
  Cover := c.Cover
  coveringPoint := c.proj
  covering := c.covering
  surj := c.surjective

/-- Any such base variety gives a marked base. -/
def mark (quasiProjective : IsQuasiProjective (S.baseChange (Sp.map (fieldInclusion h))).π) : MarkedBase :=
  ofCover E S h quasiProjective (exists_cover E S).choose_spec.some

end

private lemma induced {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [Plots X]
    {p : E → X} (hp : IsLocalHomeomorph p) (e : E) :
    letI := Plots.induced p; HolIsoAt p e := by
  obtain ⟨f, he, rfl⟩ := hp e
  have hr : f ∘ f.symm =ᶠ[𝓝 (f e)] id :=
    (f.open_target.eventually_mem (f.map_source he)).mono fun _ => f.right_inv
  let := Plots.induced f
  refine ⟨regAt_induced _ hp.continuous, f.symm, ?_,
    (f.open_source.eventually_mem he).mono fun _ => f.left_inv, hr⟩
  refine regAt_induced_of_comp f ?_ (regAt_id.congr hr.symm)
  exact (f.open_target.eventually_mem (f.map_source he)).mono fun _ => f.symm.continuousAt

variable (W : MarkedBase)

/-- Plots on the universal cover; opt in by local instance. -/
abbrev plots : Plots W.Cover := Plots.induced W.coveringPoint

attribute [local instance] plots

theorem holIsoAt_coveringPoint (t : W.Cover) : HolIsoAt W.coveringPoint t :=
  induced W.covering.isLocalHomeomorph t

theorem manifold : CManifold W.Cover :=
  ⟨fun t => ⟨_, (W.holIsoAt_coveringPoint t).hasDim_iff.mpr (W.model.π.hasDim_an _)⟩⟩

attribute [local instance] manifold

instance : T2Space W.Cover := Curves.Covering.t2Space W.covering

instance : StronglyLocallyContractibleSpace W.Cover := CManifold.slc _

instance : LocallyCompactSpace W.Cover := HasBump.locallyCompactSpace _

theorem holAt_baseChangeCoveringPoint (h : W.field ≤ K) (t : W.Cover) : HolAt (W.baseChangeCoveringPoint h) t :=
  ((W.cart h).pb.regAt_anHomeomorph_symm _ _).comp (W.holIsoAt_coveringPoint t).holAt

def support (h : W.field ≤ K) (t : W.Cover) := (W.baseChangeCoveringPoint h t).val.support

theorem denseRange_support (h : W.field ≤ K) : DenseRange (W.support h) := by
  unfold DenseRange
  change Dense (range ((W.baseChange h).π.anSupport (complexPoint K) ∘ W.baseChangeCoveringPoint h))
  rw [(W.surjective_baseChangeCoveringPoint h).range_comp]
  exact (W.baseChange h).π.denseRange_anSupport _

/-- Inverse image of a nonempty Zariski open is connected and dense. -/
theorem holLarge_support_preimage (h : W.field ≤ K) {U : Set (W.baseChange h).X} (hU : IsOpen U) (hne : U.Nonempty) :
    HolLarge (W.support h ⁻¹' U) := by
  have hh t := (W.holAt_baseChangeCoveringPoint h t).subtype_val
  apply HolLarge.scheme_preimage hh hU
  exact Scheme.pt.dense_hol_preimage hh hU ((W.denseRange_support h).exists_mem_open hU hne)

end MarkedBase

attribute [local instance] MarkedBase.plots MarkedBase.manifold

variable {V W : MarkedBase}

namespace AffineProbe.IsChart

variable {P : AffineProbe W K} (hP : P.IsChart)
include hP

theorem holLarge_range_lift [Nontrivial P.A] : HolLarge (range P.lift) := by
  have := hP.immersion
  rw [show range P.lift = W.support P.le ⁻¹' range P.chart from Set.ext hP.mem_range_lift]
  exact W.holLarge_support_preimage P.le P.chart.isOpenEmbedding.isOpen_range (range_nonempty _)

theorem connected [Nontrivial P.A] : ConnectedSpace P.LiftedPoint :=
  hP.isOpenEmbedding_lift.isEmbedding.toHomeomorph.connectedSpace_iff.mpr
    (isConnected_iff_connectedSpace.mp hP.holLarge_range_lift.connected)

theorem preconnected : PreconnectedSpace P.LiftedPoint := by
  cases isEmpty_or_nonempty P.LiftedPoint with
  | inl _ => infer_instance
  | inr h =>
    have := (P.eval h.some).toRingHom.domain_nontrivial
    have := hP.connected
    infer_instance

end AffineProbe.IsChart

namespace MarkedBaseMap

theorem exists_pointed_map
    (h : W.field ≤ V.field) (f : V.model.X ⟶ W.model.X)
    (w : f ≫ W.model.π = V.model.π ≫ Sp.map (fieldInclusion h))
    (s : V.Cover) (t : W.Cover) (e : (W.coveringPoint t).val = f.pt (V.coveringPoint s).val) :
    ∃ j : MarkedBaseMap V W, j.f = f ∧ j.lift s = t := by
  let a : C(V.Cover, W.model.pt (complexPoint W.field)) :=
    ⟨(f.anSq _ w (complexPoint_fieldInclusion _)) ∘ V.coveringPoint, (f.continuous_anSq _ _ _).comp V.covering.continuous⟩
  obtain ⟨g, ⟨h1,h2⟩, _⟩ :=
    W.covering.existsUnique_continuousMap_lifts a s t (Subtype.ext e)
  exact ⟨⟨h, f, w, g, g.continuous, fun u => congrArg Subtype.val (congrFun h2 u)⟩, rfl, h1⟩

theorem exists_map
    (h : W.field ≤ V.field) (f : V.model.X ⟶ W.model.X)
    (w : f ≫ W.model.π = V.model.π ≫ Sp.map (fieldInclusion h)) :
    ∃ j : MarkedBaseMap V W, j.f = f := by
  obtain ⟨s⟩ := (inferInstance : Nonempty V.Cover)
  obtain ⟨t,e⟩ := W.surj (f.anSq _ w (complexPoint_fieldInclusion _) (V.coveringPoint s))
  obtain ⟨j,jf,_⟩ := exists_pointed_map h f w s t (congrArg Subtype.val e)
  exact ⟨j,jf⟩

lemma hol (j : MarkedBaseMap V W) (s : V.Cover) : HolAt j.lift s := by
  refine regAt_induced_of_comp W.coveringPoint (Eventually.of_forall (fun _ => j.continuous.continuousAt)) ?_
  have e : W.coveringPoint ∘ j.lift = j.f.anSq _ j.over (complexPoint_fieldInclusion _) ∘ V.coveringPoint :=
    funext fun t => Subtype.ext (j.coveringPoint t)
  rw [e]
  exact (j.f.regAt_anSq _ _ _ _).comp (V.holIsoAt_coveringPoint s).holAt

end MarkedBaseMap

namespace MarkedBase
variable (W)

/-- Generic over the algebraic numbers, on the universal cover. -/
def Generic (t : W.Cover) : Prop :=
  IsGenericPoint (W.support W.field_le_qbar t) univ

theorem integral : IsIntegral W.model.X :=
  have := GeometricallyConnected.connectedSpace_of_subsingleton W.model.π
  W.model.π.isIntegral_of_smooth

theorem integral_baseChange (h : W.field ≤ K) : IsIntegral (W.baseChange h).X :=
  have := W.geometricallyConnected_baseChange h
  have := W.smooth_baseChange h
  have := GeometricallyConnected.connectedSpace_of_subsingleton (W.baseChange h).π
  (W.baseChange h).π.isIntegral_of_smooth

theorem generic_locus :
    HolLarge {t | W.Generic t} ∧ IsGδ {t | W.Generic t} := by
  have := W.integral_baseChange W.field_le_qbar
  let g := genericPoint (W.baseChange W.field_le_qbar).X
  have hg : IsGenericPoint g univ := genericPoint_spec _
  have e : {t | W.Generic t} = {t | W.support W.field_le_qbar t = g} :=
    Set.ext fun _ => ⟨fun ht => IsGenericPoint.eq ht hg,
      fun ht => by
        change W.support _ _ = g at ht
        change IsGenericPoint _ _
        exact ht.symm ▸ hg⟩
  -- As elsewhere (e.g., Geo.Theta.Spread)
  have : Countable qbar := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar).trans (by simp))
  have := (W.baseChange W.field_le_qbar).π.firstCountableTopology
  rw [e]
  exact generic_support_large
    (fun t => (W.holAt_baseChangeCoveringPoint W.field_le_qbar t).subtype_val)
    (fun _ => Scheme.le_iff_specializes.mpr (hg.specializes trivial))
    (fun _ h hgU => (W.holLarge_support_preimage W.field_le_qbar h ⟨g,hgU⟩).dense)

theorem dense_generic : Dense {t | W.Generic t} := W.generic_locus.1.dense

theorem connected_generic : IsConnected {t | W.Generic t} := W.generic_locus.1.connected

theorem cart_baseChangeCoveringPoint (h : W.field ≤ K) (t : W.Cover) :
    (W.cart h).hom.pt (W.baseChangeCoveringPoint h t).val = (W.coveringPoint t).val :=
  congrArg Subtype.val ((W.baseChangeHomeomorph h).apply_symm_apply (W.coveringPoint t))

end MarkedBase

namespace AffineProbe

variable (P : AffineProbe W K)

/-- Plots for `LiftedPoint`; opt in by local instance. They use the
local homeomorphism `point`. (Not via any unfolding of `LiftedPoint` into a subtype
and getting an instance there.) -/
abbrev plots : Plots P.LiftedPoint := Plots.induced P.point

attribute [local instance] plots

theorem holIsoAt_point (v : P.LiftedPoint) : HolIsoAt P.point v :=
  MarkedBase.induced P.isLocalHomeomorph_point v

theorem holAt_eval (a : P.A) (v : P.LiftedPoint) : HolAt (fun u => P.eval u a) v :=
  (Sol.regAt_apply _ _).comp (P.holIsoAt_point v).holAt

theorem IsChart.holIsoAt_chartPoint {P : AffineProbe W K} (hP : P.IsChart) (x : P.Points) :
    HolIsoAt P.chartPoint x :=
  have := hP.immersion
  (P.chart.holIsoAt_an _ _).comp
    (.ofHomeomorph _ (Sol.regAt_ptHomeo _) (Sol.regAt_ptHomeo_symm _))

theorem IsChart.holIsoAt_lift {P : AffineProbe W K} (hP : P.IsChart) (v : P.LiftedPoint) :
    HolIsoAt P.lift v := by
  have h : HolIsoAt (W.baseChangeCoveringPoint P.le) (P.lift v) :=
    HolIsoAt.comp (.ofHomeomorph _
      ((W.cart _).pb.regAt_anHomeomorph_symm _ _)
      ((W.cart _).pb.regAt_anHomeomorph _ _)) (W.holIsoAt_coveringPoint _)
  apply (h.postcomp_iff P.continuous_lift.continuousAt).mp
  rw [show W.baseChangeCoveringPoint P.le ∘ P.lift = P.chartPoint ∘ P.point from funext P.baseChangeCoveringPoint_lift]
  exact (hP.holIsoAt_chartPoint _).comp (P.holIsoAt_point v)

end AffineProbe

end OAI.NumberTheory.Transcendence.PeriodSystems

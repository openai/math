module
public import OAI.Yamabe.Manifolds.Tube.Domains
public import OAI.Yamabe.Manifolds.ThreeTorus
import Mathlib.Topology.Order.IsLocallyClosed
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.Tube.Gluing
import OAI.Yamabe.Manifolds.Space.Basic
public import OAI.Yamabe.Manifolds.Tube.Covers
public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.Tube.Boundary
import OAI.Yamabe.Manifolds.Submanifolds
public import OAI.Yamabe.Localization.SmallEnergyBounds
public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
import OAI.Yamabe.TorusCap.Boundary.CollarCut
import OAI.Yamabe.Localization.EnergyPullback
import OAI.Yamabe.TorusCap.BoundaryHolonomyPullback
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.Manifolds.FramedBundle.Basic
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Monopole.EquationPullback
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

namespace OAI

/-! # The layer domain -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Set Manifolds

/--
A fixed finite tube considered as its own (noncompact) manifold.
No artificial boundary at the outer endpoint(s).
-/
def layer (s : Side) : Set (ℝ × Tor3) :=
  s.span (1/4) ×ˢ univ

abbrev Layer (s : Side) := ↥(layer s)

namespace Layer

open Classical in
def tube (s : Side) : Tube (Layer s) Tor3 where
  side := s
  width := 1/4
  width_pos := by norm_num
  embedding x :=
    if h : x ∈ layer s then ⟨x, h⟩
    else ⟨(0, x.2), s.zero_mem (by norm_num), trivial⟩
  inv := Subtype.val
  left_inv := by
    intro x hx
    beta_reduce
    rw [dite_eq_left (show x ∈ layer s from hx)]

lemma dom (s : Side) : (tube s).domain = layer s := rfl
lemma side (s : Side) : (tube s).side = s := rfl
lemma width (s : Side) : (tube s).width = 1/4 := rfl
lemma val_emb {s : Side} {x} (hx : x ∈ layer s) : (tube s x).val = x :=
  (tube s).left_inv hx

lemma emb_val {s : Side} (x : Layer s) : tube s x.val = x :=
  Subtype.ext (val_emb x.property)

lemma range_eq (s : Side) : (tube s).range = univ :=
  eq_univ_of_forall (fun x => ⟨_, x.property, emb_val x⟩)

lemma dense_interior (s : Side) : layer s ⊆ closure (interior (layer s)) := by
  rw [layer, interior_prod_eq, interior_univ, closure_prod_eq, closure_univ]
  refine prod_mono ?_ Subset.rfl
  cases s
  · rw [Side.span, interior_Ioc, closure_Ioo (by norm_num)]
    exact Ioc_subset_Icc_self
  · rw [Side.span, interior_Ico, closure_Ioo (by norm_num)]
    exact Ico_subset_Icc_self
  · rw [Side.span, interior_Ioo]
    exact subset_closure

lemma interior_or_seam {s : Side} (x : Layer s) :
    x.val ∈ interior (layer s) ∨ x ∈ (tube s).seam := by
  by_cases h : x.val.1 = 0
  · right
    exact ⟨x.val.2, by rw [Tube.centralSlice, ← h, Prod.mk.eta, emb_val]⟩
  left
  change x.val ∈ interior (s.span (1/4) ×ˢ univ)
  rw [interior_prod_eq, interior_univ]
  refine ⟨?_, trivial⟩
  have hx := x.property.1
  cases s
  · rw [Side.span, interior_Ioc]
    exact ⟨hx.1, lt_of_le_of_ne hx.2 h⟩
  · rw [Side.span, interior_Ico]
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h), hx.2⟩
  · rw [Side.span, interior_Ioo]
    exact hx

lemma open_layer : IsOpen (layer .both) :=
  isOpen_Ioo.prod isOpen_univ

instance (s : Side) : LocallyCompactSpace (Layer s) := by
  have span : IsLocallyClosed (s.span (1/4)) := by
    cases s
    · exact isLocallyClosed_Ioc
    · exact isLocallyClosed_Ico
    · exact isLocallyClosed_Ioo
  have prod : IsLocallyClosed (layer s) := by
    rw [layer, prod_univ]
    exact span.preimage continuous_fst
  exact prod.locallyCompactSpace

end Layer

end Yamabe.Localization.Seam.Frontier

end
end OAI

namespace OAI

/-! # Layer tube -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Set Manifolds

namespace Layer

lemma smooth_val (s : Side) : Smooth ⊤ (Subtype.val : Layer s → ℝ × Tor3) :=
  smooth_subtype_val

lemma good (s : Side) : (tube s).Regular where
  smoothOn := smoothOn_subtype_iff.mpr <|
    smoothOn_id.congr (fun _ h => val_emb h)
  smoothOn_inv := (smooth_val s).smoothOn
  sub := subset_univ _
  nhds := by
    rw [range_eq]
    intro x _
    exact Filter.univ_mem

end Layer

end Yamabe.Localization.Seam.Frontier

end
end OAI

namespace OAI

/-! # Layer venue -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Set Topology Manifolds

namespace Layer

instance (s : Side) : RegularModel (Layer s) ⊤ :=
  reg_subtype (tube s).uniqueDiffOnLeaves_domain (dense_interior s)

instance : Boundaryless (Layer .both) :=
  full_subtype_open open_layer

lemma covers (s : Side) : (tube s).Covers := by
  intro x
  refine (interior_or_seam x).imp (fun h => ?_) id
  exact inside_subtype_iff.mpr ⟨Boundaryless.inside _, mem_interior_iff_mem_nhds.mp h⟩

instance (s : Side) : HasBoundaryCharts (Layer s) ⊤ :=
  (good s).half (covers s)

lemma invertible_val (s : Side) (x : Layer s) :
    (diff Subtype.val x).IsInvertible :=
  (good s).invertible_inv (by rw [range_eq]; trivial)

end Layer

end Yamabe.Localization.Seam.Frontier

end
end OAI

namespace OAI

/-! # Restrict to a layer -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Filter Topology Set Manifolds Monopole TorusCap TorusCap.Boundary.Collar
open scoped Yamabe.NormedInstances

namespace Layer

def equation (s : Side) : Equation (Layer s) :=
  cylinderEquation.pull Subtype.val

theorem collarCompatible (s : Side) : CollarCompatible (tube s) 1 (equation s) := by
  refine ⟨good s, FramedBundle.Compatible.one, ?_, ?_⟩
  · rw [FramedBundle.bundle_one, Bundle.rotationBundle_one]
    exact good_cylinderEquation.pull (smooth_val s) (invertible_val s) Bundle.regular_one
  have rot : (1 : FramedBundle (Layer s) Tor3 SpinGaugeGroup).rotationBundle = 1 := FramedBundle.push_one _
  rw [rot, StandardEquation, cutQ, FramedBundle.bundle_one, FramedBundle.frame_one, inv_one, Bundle.pull_one, Equation.frameW_one]
  have ud := (tube s).uniqueDiffOnLeaves_domain
  have e : EqOn (Subtype.val ∘ (tube s).embedding) id (tube s).domain :=
    fun _ hx => val_emb hx
  exact (Equation.pullW_comp ud uniqueDiffOnLeaves_univ ((smooth_val s).of_le le_top).smoothOn
    ((good s).smoothOn.of_le le_top) (mapsTo_univ _ _) _).symm.trans
      ((Equation.pullW_congr e cylinderEquation).trans (Equation.pullW_id ud cylinderEquation))

venues X E

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma equation_restrict {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}
    (ok : CollarCompatible t B q) {s : Side} (hm : MapsTo (Subtype.val : Layer s → Cyl) univ t.domain) :
    let f := t.embedding ∘ (Subtype.val : Layer s → Cyl)
    let k := B.frame⁻¹ ∘ (Subtype.val : Layer s → Cyl)
    equation s = (q.pull f).frame (B.bundle.pull f).rotationBundle (1 : Bundle (Layer s) SpinGaugeGroup).rotationBundle (SpinGaugeGroup.rot ∘ k) := by
  intro f k
  have a : SpinGaugeGroup.rot ∘ k = B.rotationBundle.frame⁻¹ ∘ Subtype.val := by
    funext x
    exact map_inv SpinGaugeGroup.rot _
  rw [a, Bundle.rotationBundle_one]
  have agr : (cutQ t B.rotationBundle q).AgreesOn cylinderEquation t.domain := ok.equation_on_collar
  have hb : B.rotationBundle.Compatible t := ok.bundle.push _
  have hi := hb.smooth_frame.smoothBundleMapOn.inv.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  have sv : SmoothOn 1 (Subtype.val : Layer s → Cyl) univ := ((smooth_val s).of_le le_top).smoothOn
  refine (Equation.agreesOn_univ.mp (agr.pullW hm)).symm.trans ?_
  refine (Equation.agreesOn_univ.mp
    (Equation.pullW_frameW uniqueDiffOnLeaves_univ t.uniqueDiffOnLeaves_domain sv hm hi _)).trans ?_
  have comp : q.pull f = (q.pullW t.embedding t.domain).pull Subtype.val :=
    Equation.agreesOn_univ.mp <| Equation.pullW_comp uniqueDiffOnLeaves_univ t.uniqueDiffOnLeaves_domain
      (ok.tube.smoothOn.of_le le_top) sv hm q
  rw [comp]
  rfl

/-- Replace the ambient tube by the fixed layer, preserving cut data. -/
theorem restrict {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}
    (ok : CollarCompatible t B q) {s : Side} (side : t.side = s) (width : t.width = 1/4)
    {z : Configuration X} (smooth : B.bundle.SmoothConfig ⊤ z) (sol : q.operator B.bundle z = 0)
    {L ε : ℝ} (hd : SmallEnergyOn q B.bundle z L ε t.range) :
    ∃ w : Configuration (Layer s), (1 : Bundle (Layer s) SpinGaugeGroup).SmoothConfig ⊤ w ∧
      (equation s).operator 1 w = 0 ∧ SmallEnergyOn (equation s) 1 w L ε univ ∧
      EqOn (cutConfig (tube s) 1 w) (cutConfig t B z) (layer s) := by
  -- uncutConfig cutConfig = pull from original via t ∘ val and gauge.
  let val : Layer s → Cyl := Subtype.val
  have d : t.domain = layer s := by rw [Tube.domain, Tube.span, side, width]; rfl
  have hv (x : Layer s) : val x ∈ t.domain := d.symm ▸ x.property
  have hm : MapsTo val univ t.domain := fun x _ => hv x
  let f := t.embedding ∘ val
  let k := B.frame⁻¹ ∘ val
  have sv : Smooth ⊤ val := smooth_val s
  have sf : Smooth ⊤ f := smoothOn_univ.mp (ok.tube.smoothOn.comp sv.smoothOn hm)
  have hi (x) : (Manifolds.diff f x).IsInvertible := by
    rw [Manifolds.diff, diffWithin_comp (mem_univ x) uniqueDiffOnLeaves_univ
      ((ok.tube.smoothOn _ (hv x)).of_le le_top) ((sv x).of_le le_top) hm]
    exact (ok.tube.invertible (hv x)).comp (invertible_val s x)
  have inj : Function.Injective f :=
    fun x y h => Subtype.ext (t.injOn (hv x) (hv y) h)
  have hk : (B.bundle.pull f).SmoothBundleMap 1 ⊤ k := Bundle.smoothBundleMapOn_univ.mp (ok.bundle.smooth_frame.smoothBundleMapOn.inv.pull sv.smoothOn hm)
  let w := (B.bundle.pull f).act 1 k (Configuration.pull f z)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · exact (smooth.pull (sf.of_le le_top) (ok.bundle.regular_bundle.of_le le_top)).act
      ((ok.bundle.regular_bundle.pull sf).of_le le_top) Bundle.regular_one (hk.of_le le_top)
  · rw [equation_restrict ok hm]
    have qb : (q.pull f).RegularBackground (B.bundle.pull f).rotationBundle :=
      ok.validEquation.pull sf hi (ok.bundle.regular_bundle.push SpinGaugeGroup.rot)
    have zb := smooth.pull (sf.of_le le_top) (ok.bundle.regular_bundle.of_le le_top)
    refine (Equation.operator_frame qb ((ok.bundle.regular_bundle.pull sf).of_le le_top) Bundle.regular_one
      (hk.of_le le_top) (zb.of_le le_top)).trans ?_
    rw [Equation.operator_pull (sf.of_le le_top) hi (ok.bundle.regular_bundle.of_le le_top) (smooth.of_le le_top), sol]
    funext y
    exact map_zero (SpinGaugeGroup.out (k y))
  · rw [equation_restrict ok hm]
    refine pull_smallEnergy ok.bundle.regular_bundle Bundle.regular_one smooth sf hi inj hk hd ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨_, hv x, rfl⟩
  have e : uncutConfig (tube s) 1 (cutConfig t B z) = w := by
    change (1 : Bundle (Layer s) SpinGaugeGroup).act 1 1 (Configuration.pull val _) = w
    rw [Bundle.act_one]
    exact BoundaryHolonomy.pull_cut ok.tube ok.bundle (sv.of_le le_top) hm z
  rw [← e]
  exact cutConfig_uncutConfig (good s) FramedBundle.Compatible.one _

end Layer

end Yamabe.Localization.Seam.Frontier

end

end OAI

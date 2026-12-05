module
public import OAI.Yamabe.Localization.TorusAnnulus
public import OAI.Yamabe.Manifolds.Tube.Gluing
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Manifolds.Tube.Domains
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Localization.SpinRate
import OAI.Yamabe.Monopole.AlmostKahlerOrbits
import OAI.Yamabe.Manifolds.FiniteProducts
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace OAI

/-! Restriction and extension of corridors along a gluing seam. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Holonomy.Transfer
open Set Filter Topology
open Manifolds Monopole
open scoped Yamabe.NormedInstances

venue X E4
venue A E4
variable {B : Type} [TopologicalSpace B] [Space B]
variable {g : Glue A B X Tor3} {oA : Orientation A} {oX : Orientation X}
  {bA : HybridGeometry A} {bX : HybridGeometry X} {R : ℝ}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Model A E4] [MeasurableSpace A] [T2Space A]
    [SecondCountableTopology A] [LocallyCompactSpace A] [BorelSpace A] [Unparameterized A] [RegularModel A ⊤] in
/-- A corridor ending on the seam lies on one side of the gluing.
When the right side is dark, this must be the left side. -/
private lemma mapsTo_left {c : TorusAnnulus X}
    (hg : g.Regular) (hd : ∀ y, bX.σ (g.right y) = 0)
    (hv : c.Valid oX bX R) (hm : c.Matches g.tube) :
    MapsTo c.parametrization c.domain (range g.left) := by
  let S : Set (ℝ × Tor3) := Ioc c.innerRadius c.outerRadius ×ˢ univ
  have hsub : S ⊆ c.domain := prod_mono Ioc_subset_Icc_self Subset.rfl
  have hpre : IsPreconnected (c.parametrization '' S) :=
    (isPreconnected_Ioc.prod isPreconnected_univ).image _ (hv.so.continuousOn.mono hsub)
  have hleft : (c.parametrization '' S ∩ range g.left).Nonempty := by
    obtain ⟨r, hlo, hhi⟩ := exists_between
      (show c.outerRadius / 2 < c.outerRadius by linarith [hv.innerRadius_pos, hv.innerRadius_le])
    have hb := hv.calibratedBand (r, 0) ⟨⟨hlo, hhi⟩, mem_univ _⟩
    refine ⟨c.parametrization (r, 0), ⟨_, ⟨⟨hv.innerRadius_le.trans_lt hlo, hhi.le⟩, mem_univ _⟩, rfl⟩, ?_⟩
    apply (g.cases _).resolve_right
    rintro ⟨y, hy⟩
    rw [← hy, hd] at hb
    exact zero_ne_one hb
  rintro ⟨r, y⟩ ⟨⟨hlo, hhi⟩, -⟩
  change c.innerRadius ≤ r at hlo
  rcases hlo.eq_or_lt with rfl | hlo'
  · exact ⟨_, (g.left_mid y).trans (hm.ann y).symm⟩
  apply (g.cases _).resolve_right
  intro h
  obtain ⟨-, ⟨x, hx, rfl⟩, hseam⟩ := isPreconnected_closed_iff.mp hpre _ _
    hg.closed_left hg.closed_right (by rw [g.cover]; exact subset_univ _) hleft
    ⟨_, ⟨(r, y), ⟨⟨hlo', hhi⟩, mem_univ _⟩, rfl⟩, h⟩
  rw [g.inter] at hseam
  obtain ⟨z, hz⟩ := hseam
  have h0 : (c.innerRadius, z) ∈ c.domain := ⟨⟨le_rfl, hlo.trans hhi⟩, mem_univ _⟩
  exact hx.1.1.ne (congrArg Prod.fst (hv.inj h0 (hsub hx) ((hm.ann z).trans hz)))

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace A] [T2Space A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [BorelSpace A] [Unparameterized A] in
/-- Validity is invariant when we realize the same corridor through
the left piece or in the whole. -/
private lemma valid_iff
    (hg : g.Regular) (hp : oA.PreservesOrientation oX g.left) (hm : bA.Matches bX g.left)
    (c : TorusAnnulus A) (a : ℝ × Tor3 → X)
    (h0 : 0 < c.innerRadius) (hr : c.innerRadius ≤ c.outerRadius / 2)
    (hca : SmoothOn ⊤ c.parametrization c.domain) (ha : SmoothOn ⊤ a c.domain)
    (he : EqOn a (g.left ∘ c.parametrization) c.domain) :
    c.Valid oA bA R ↔ (⟨c.innerRadius, c.outerRadius, a, c.coframe⟩ : TorusAnnulus X).Valid oX bX R := by
  have hu : UniqueDiffOnLeaves c.domain :=
    (uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc (by linarith))).prod uniqueDiffOnLeaves_univ
  have hsub : c.outerBand ⊆ c.domain :=
    fun _ hx => ⟨⟨hr.trans hx.1.1.le, hx.1.2.le⟩, hx.2⟩
  have hm' (y : A) : bA.MatchesUnderLinearMap bX y (g.left y) (Manifolds.diff g.left y) := hm y
  have hs {x} (hx : x ∈ c.domain) : bA.σ (c.parametrization x) = bX.σ (a x) := by
    rw [he hx]
    exact (hm' _).σ
  have hd {x} (hx : x ∈ c.domain) : diffWithin a c.domain x = Manifolds.diff g.left (c.parametrization x) ∘L
      diffWithin c.parametrization c.domain x := by
    rw [diffWithin_congr_on hx he]
    exact diffWithin_comp_smoothAt hx hu (hg.smooth_left.of_le le_top _) (hca.of_le le_top x hx)
  have hmet : EqOn (Riemannian.pullWithin a c.domain bX.g) (Riemannian.pullWithin c.parametrization c.domain bA.g) c.domain := by
    intro x hx
    unfold Riemannian.pullWithin
    rw [he hx, hd hx, (hm' _).g]
    rfl
  have hpos : c.coframe.orient.PreservesOrientationOn oA c.parametrization c.domain ↔ c.coframe.orient.PreservesOrientationOn oX a c.domain := by
    unfold Orientation.PreservesOrientationOn
    refine forall₂_congr fun x hx => ?_
    rw [he hx, hd hx]
    have hi := hp (c.parametrization x) (mem_univ _)
    exact ⟨fun p => hi.comp p, fun p => p.of_comp_left hi⟩
  have hak (hb : ∀ x ∈ c.outerBand, bA.σ (c.parametrization x) = 1)
      {x} (hx : x ∈ c.outerBand) :
      TwistedAlmostKahler.mpull a bX.kahlerData =ᶠ[𝓝 x] TwistedAlmostKahler.mpull c.parametrization bA.kahlerData := by
    have ho : IsOpen c.outerBand := isOpen_Ioo.prod isOpen_univ
    filter_upwards [ho.mem_nhds hx] with y hy
    have nh : c.domain ∈ 𝓝 y := mem_of_superset (ho.mem_nhds hy) hsub
    have hpos' : 0 < bA.σ (c.parametrization y) := (hb y hy).symm ▸ zero_lt_one
    unfold TwistedAlmostKahler.mpull
    rw [he (hsub hy), ← diffWithin_of_mem a nh, hd (hsub hy),
      diffWithin_of_mem c.parametrization nh, TwistedAlmostKahler.pull_comp, (hm' _).almostKahler hpos']
    rfl
  constructor
  · intro h
    have hi : InjOn a c.domain := fun x hx y hy hxy =>
      h.inj hx hy (g.left_inj ((he hx).symm.trans (hxy.trans (he hy))))
    refine ⟨h0, hr, h.log_le, ha, hi, h.solder, hmet.trans h.metric, hpos.mp h.pos,
      h.distortion, ?_, ?_, h.thick, h.speed, ?_⟩
    · exact fun x hx hσ => h.thin x hx (lt_of_lt_of_eq hσ (hs hx).symm)
    · exact fun x hx => (hs (hsub hx)).symm.trans (h.calibratedBand x hx)
    · exact fun x hx i hi => (h.tiny x hx i hi).congr_of_eventuallyEq (hak h.calibratedBand hx)
        EventuallyEq.rfl
  · intro h
    have hi : InjOn c.parametrization c.domain := fun x hx y hy hxy =>
      h.inj hx hy ((he hx).trans ((congrArg g.left hxy).trans (he hy).symm))
    have hb : ∀ x ∈ c.outerBand, bA.σ (c.parametrization x) = 1 :=
      fun x hx => (hs (hsub hx)).trans (h.calibratedBand x hx)
    refine ⟨h0, hr, h.log_le, hca, hi, h.solder, hmet.symm.trans h.metric, hpos.mpr h.pos,
      h.distortion, ?_, hb, h.thick, h.speed, ?_⟩
    · exact fun x hx hσ => h.thin x hx (lt_of_lt_of_eq hσ (hs hx))
    · exact fun x hx i hi => (h.tiny x hx i hi).congr_of_eventuallyEq (hak hb hx).symm
        EventuallyEq.rfl

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace A] [T2Space A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [BorelSpace A] [Unparameterized A] in
public theorem eHol_left
    (hg : g.Regular) (hp : oA.PreservesOrientation oX g.left) (hm : bA.Matches bX g.left)
    (hd : ∀ y, bX.σ (g.right y) = 0)
    (h : ExteriorHolonomy oX bX R g.tube) : ExteriorHolonomy oA bA R g.leftTube := by
  obtain ⟨c, hv, ht⟩ := h
  have hleft := mapsTo_left hg hd hv ht
  let c' : TorusAnnulus A := ⟨c.innerRadius, c.outerRadius, g.leftInv ∘ c.parametrization, c.coframe⟩
  have he : EqOn c.parametrization (g.left ∘ c'.parametrization) c'.domain :=
    fun _ hx => (g.left_leftInv (hleft hx)).symm
  refine ⟨c', (valid_iff hg hp hm c' c.parametrization hv.innerRadius_pos hv.innerRadius_le
    (hg.smoothOn_left.comp hv.so hleft) hv.so he).mpr hv, ⟨?_, ht.solder⟩⟩
  intro y
  change g.leftInv (c.parametrization (c.innerRadius, y)) = _
  rw [ht.ann, ← g.left_mid, g.left_inv]

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace A] [T2Space A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [BorelSpace A] [Unparameterized A] in
public theorem eHol_of_left
    (hg : g.Regular) (hp : oA.PreservesOrientation oX g.left) (hm : bA.Matches bX g.left)
    (h : ExteriorHolonomy oA bA R g.leftTube) : ExteriorHolonomy oX bX R g.tube := by
  obtain ⟨c, hv, ht⟩ := h
  exact ⟨_, (valid_iff hg hp hm c (g.left ∘ c.parametrization) hv.innerRadius_pos hv.innerRadius_le hv.so
    (hg.smooth_left.comp_smoothOn hv.so) (fun _ _ => rfl)).mp hv,
    ⟨fun y => (congrArg _ (ht.ann y)).trans (g.left_mid y), ht.solder⟩⟩

end Yamabe.Localization.Holonomy.Transfer

end OAI

namespace OAI

/-! Restrict corridor existence to an exterior. -/

namespace Yamabe.Localization.Holonomy
open Yamabe.Manifolds
open scoped Yamabe.NormedInstances

variable {B : Type} [TopologicalSpace B] [Space B]
venue X E4
venue A E4

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace A] [T2Space A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [BorelSpace A] [Unparameterized A] in
public theorem ExteriorHolonomy.left {g : Glue A B X Tor3} {oA : Orientation A} {oX : Orientation X}
    {bA : HybridGeometry A} {bX : HybridGeometry X} {R : ℝ}
    (hg : g.Regular) (hp : oA.PreservesOrientation oX g.left) (hm : bA.Matches bX g.left)
    (hd : ∀ y, bX.σ (g.right y) = 0)
    (h : ExteriorHolonomy oX bX R g.tube) :
    ExteriorHolonomy oA bA R g.leftTube :=
  Transfer.eHol_left hg hp hm hd h

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace A] [T2Space A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [BorelSpace A] [Unparameterized A] in
public theorem ExteriorHolonomy.of_left {g : Glue A B X Tor3} {oA : Orientation A}
    {oX : Orientation X}
    {bA : HybridGeometry A} {bX : HybridGeometry X} {R : ℝ}
    (hg : g.Regular) (hp : oA.PreservesOrientation oX g.left) (hm : bA.Matches bX g.left)
    (h : ExteriorHolonomy oA bA R g.leftTube) :
    ExteriorHolonomy oX bX R g.tube :=
  Transfer.eHol_of_left hg hp hm h

end Yamabe.Localization.Holonomy

end OAI

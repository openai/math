module

public import OAI.Yamabe.Localization.SurgeryEquationsDef
import OAI.Yamabe.Localization.SmoothSystems
import OAI.Yamabe.Localization.EquationNaturality
import OAI.Yamabe.Localization.CapReplacement
import OAI.Yamabe.Manifolds.Solder.OrientedFrames
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.TorusCap.DiskBundle.SpinCompatibility
import OAI.Yamabe.Localization.SeamTube
import OAI.Yamabe.TorusCap.Hexagonal.Identities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Riemannian.SmoothFamilies
import OAI.Yamabe.Manifolds.Solder.Orientation
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Fredholm.LinearSign

/-!
Transporting coframes and constructing a compatible family of monopole equations through cap
replacement.
-/

namespace OAI

noncomputable section
open Set Filter Topology

namespace Yamabe.Localization
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open TorusCap

open Boundary.Collar

public theorem associatedEquation_drumBase (p : Slope) (B t : ℝ) :
    (drumBase p).AssociatedEquation DiskBundle.orient 1 (DiskBundle.equation p) B t := by
  refine ⟨DiskBundle.good_equation p, coframe_identities.orient_coframe p, rfl, ?_⟩
  rw [DiskBundle.equation_ordinary, HybridGeometry.equation_of_σ_zero (by rfl)]
  rfl

namespace CapReplacement

theorem associatedEquation_hexBase (B t : ℝ) :
    hexBase.AssociatedEquation (Orientation.real.prod threeTorusOrientation) 1 cylinderEquation B t := by
  refine ⟨good_cylinderEquation, Hexagonal.geometry.orient, rfl, ?_⟩
  rw [cylinderEquation_eq, HybridGeometry.equation_of_σ_zero (by rfl)]
  rfl

section Endpoints
venues X E

structure Endpoint (T : Tube X Tor3) (a : HybridGeometry X) (o : Orientation X)
    (P : FramedBundle X Tor3 SO4) (q : Equation X) (B t : ℝ) : Prop where
  compatible : P.Compatible T
  associatedEquation : a.AssociatedEquation o P.bundle q B t
  good : a.Regular o
  standardEquation : StandardEquation T P q

variable {T : Tube X Tor3} {a : HybridGeometry X} {o : Orientation X}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem exists_endpoint (hd : Module.finrank ℝ E = 4)
    (ha : a.Regular o) (ho : o.Regular)
    (hT : T.Regular) (hp : T.Oriented o threeTorusOrientation)
    (hm : ∀ x ∈ T.domain, hexBase.MatchesUnderLinearMap a x (T x) (diffWithin T T.domain x))
    (B t : ℝ) :
    ∃ P q, Endpoint T a o P q B t := by
  obtain ⟨P, hP, θ, hθ, hmet, hor⟩ := Solder.exists_initial_univ hd ha.g ho
  let q := a.equation P θ B t
  have hs : a.AssociatedEquation o P q B t := ha.associatedEquation hP hθ hmet hor B t
  -- Frame change back to tube model gives (inverse) framing.
  obtain ⟨u, hu, he⟩ := (associatedEquation_hexBase B t).match_frame hs
    regular_hexBase ha Bundle.regular_one hP T.uniqueDiffOnLeaves_domain hT.smoothOn hp hm
  refine ⟨⟨P, u⁻¹⟩, q, ⟨hP, hu.inv.smoothFrameOn⟩, hs, ha, ?_⟩
  change ((q.pullW T T.domain).frameW _ 1 (u⁻¹)⁻¹ T.domain).AgreesOn cylinderEquation T.domain
  rwa [inv_inv]

venues Y F
variable {U : Tube Y Tor3} {b : HybridGeometry Y} {p : Orientation Y}
  {P : FramedBundle X Tor3 SO4} {Q : FramedBundle Y Tor3 SO4} {q : Equation X} {r : Equation Y} {B t : ℝ}

-- Match a piece to the whole. Frame compatibility follows from
-- compatibility of solders.
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
theorem Endpoint.link (h : Endpoint T a o P q B t) (k : Endpoint U b p Q r B t)
    {f : X → Y} (hf : Smooth ⊤ f) (ho : o.PreservesOrientation p f)
    (hm : a.Matches b f)
    (hd : T.domain ⊆ U.domain) (hop : IsOpen U.domain)
    (he : ∀ z ∈ T.domain, f (T z) = U z)
    (he' : ∀ z ∈ T.domain, diff f (T z) ∘L diffWithin T T.domain z = diff U z) :
    ∃ u : X → SO4,
      (Q.bundle.pull f).SmoothBundleMap P.bundle ⊤ u ∧
      (∀ z ∈ T.domain, u (T z) * Q.frame z = P.frame z) ∧
      (r.pull f).frame (Q.bundle.pull f) P.bundle u = q := by
  obtain ⟨u, hu, ha⟩ := h.associatedEquation.match_frame k.associatedEquation h.good k.good h.compatible.regular_bundle k.compatible.regular_bundle
    uniqueDiffOnLeaves_univ hf.smoothOn ho (fun x _ => hm x)
  refine ⟨u, Bundle.smoothBundleMapOn_univ.mp hu, ?_, Equation.agreesOn_univ.mp ha⟩
  intro z hz
  -- Frame compatibility along tube: whole framing followed by u
  -- equals piece framing. To compare the rotations test on outputs of
  -- model coframe. StandardEquation relates this coframe to the two solders;
  -- and u identifies those via pullback.
  apply SO4.mat_injective
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := Hexagonal.frameL.surjective w
  rw [map_mul, mul_apply_eq_comp]
  have hQ : r.solderForm (U z) (diffWithin U U.domain z v) = SO4.mat (Q.frame z) (Hexagonal.frameL v) :=
    k.standardEquation.theta z (hd hz) v
  have hP : q.solderForm (T z) (diffWithin T T.domain z v) = SO4.mat (P.frame z) (Hexagonal.frameL v) :=
    h.standardEquation.theta z hz v
  rw [← hQ, diffWithin_of_mem _ (hop.mem_nhds (hd hz)), ← he' z hz,
    ← he z hz, ← hP, ← ha.theta (mem_univ _)]
  rfl

end Endpoints

theorem endpoint_drum (p : Slope) (B t : ℝ) :
    Endpoint (DiskBundle.tube p) (drumBase p) DiskBundle.orient (DiskBundle.framedTangentBundle p) (DiskBundle.equation p) B t :=
  ⟨DiskBundle.ok_P p, associatedEquation_drumBase p B t, good_drumBase p, DiskBundle.standard_on_collar p⟩

variable {a : PairedFillings} {p : FillingSide} {B t : ℝ}
  {bE : HybridGeometry a.exterior} {exteriorBundle : FramedBundle a.exterior Tor3 SO4} {qE : Equation a.exterior}

structure CompatibleGeometries (a : PairedFillings) (p : FillingSide) (bE : HybridGeometry a.exterior)
    (b : HybridGeometry (a.filling p)) : Prop where
  good : b.Regular (a.orientation p)
  left : bE.Matches b (a.glue p).left
  right : (drumBase (a.slope p)).Matches b (a.glue p).right
  tube : ∀ x ∈ (a.glue p).tube.domain, hexBase.MatchesAt b (a.glue p).tube.embedding x

-- Data for one filling, matching the given exterior on the left
-- and the prescribed disk bundle cap on the right.
theorem exists_fields_at (ha : a.Compatible)
    (hE : Endpoint a.exteriorCollar bE a.exteriorOrientation exteriorBundle qE B t)
    {b : HybridGeometry (a.filling p)} (h : CompatibleGeometries a p bE b) :
    ∃ P q u v,
      Endpoint (a.glue p).tube b (a.orientation p) P q B t ∧
      let pact : BundleGluing a.exterior DiskBundle (a.filling p) Tor3 SO4 := ⟨exteriorBundle, DiskBundle.framedTangentBundle (a.slope p), P, u, v⟩
      pact.Compatible (a.glue p) ∧
      leftEq (a.glue p) pact q = qE ∧
      rightEq (a.glue p) pact q = DiskBundle.equation (a.slope p) := by
  obtain ⟨P, q, k⟩ := exists_endpoint Rn.finrank h.good (ha.oriented p) (ha.glue p).tube
    (ha.positive_filling_collar p)
    (fun x hx => by
      rw [diffWithin_of_mem _ ((a.glue p).isOpen_dom.mem_nhds hx)]
      exact h.tube x hx)
    B t
  let g := a.glue p
  have hg := ha.glue p
  rw [← ha.left_collar p] at hE
  obtain ⟨u, hu, hul, he⟩ := hE.link k hg.smooth_left (ha.left p) h.left
    (fun _ hz => (g.leftTube_dom.mp hz).1) g.isOpen_dom (fun _ => g.left_emb)
    (fun _ => hg.diff_left_tube)
  have hD := endpoint_drum (a.slope p) B t
  rw [← ha.right_collar p] at hD
  obtain ⟨v, hv, hvr, he'⟩ := hD.link k hg.smooth_right (ha.right p) h.right
    (fun _ hz => (g.rightTube_dom.mp hz).1) g.isOpen_dom (fun _ => g.right_emb)
    (fun _ => hg.diff_right_tube)
  exact ⟨P, q, u, v, k, ⟨hE.compatible, hD.compatible, k.compatible, hu, hv, hul, hvr⟩, he, he'⟩

theorem exists_fields (ha : a.Compatible)
    (hE : bE.Regular a.exteriorOrientation)
    {b : ∀ p, HybridGeometry (a.filling p)} (hb : ∀ p, CompatibleGeometries a p bE (b p))
    (B t : ℝ)
    (clamp : Equation a.exterior → Bundle a.exterior SpinGaugeGroup → Configuration a.exterior → ℝ) :
    ∃ f : CountTransfer.BundleData a,
      f.countTransfer.Compatible ∧ f.clamp = clamp f.exteriorEquation ∧
      bE.AssociatedEquation a.exteriorOrientation f.exteriorBundle.bundle f.exteriorEquation B t ∧
      ∀ p, (b p).AssociatedEquation (a.orientation p) (f.rotationBundle p).bundle (f.equation p) B t := by
  -- Geometry on exterior tube matches standard by restriction
  -- (either slope works).
  have hm := HybridGeometry.matchesTube_left (ha.glue .old) (hb .old).tube (hb .old).left
  rw [ha.left_collar] at hm
  obtain ⟨exteriorBundle, qE, he⟩ := exists_endpoint Rn.finrank hE ha.exterior_oriented ha.exterior_collar ha.positive_exterior_collar hm B t
  choose P q u v k using fun p => exists_fields_at ha he (hb p)
  refine ⟨⟨exteriorBundle, P, u, v, qE, q, clamp qE⟩, ?_, rfl, he.associatedEquation, fun p => (k p).1.associatedEquation⟩
  exact
    { fillings := ha
      exteriorBundle := he.compatible
      rotationBundle := fun p => (k p).1.compatible
      rotation_gluing := fun p => (k p).2.1
      exterior_equation := he.associatedEquation.good
      filling_equation := fun p => (k p).1.associatedEquation.good
      orientation_exterior := he.associatedEquation.orient
      orientation_filling := fun p => (k p).1.associatedEquation.orient
      exterior_product := he.standardEquation
      filling_product := fun p => (k p).1.standardEquation
      equation_on_exterior := fun p => (k p).2.2.1
      equation_on_cap := fun p => (k p).2.2.2 }

-- Path of solders on the old slope, transported from surgery time.
section SolderPath
variable (g : InitialCapMatching a)

-- Transport is positive by continuity of determinant from the identity.
lemma trans_pos (z) (x) (o : Fredholm.LinearOrientation E4) : o.Pos o (g.transFrame z x) := by
  apply Fredholm.LinearOrientation.pos_iff_det_pos.mpr
  have h := g.trans_smooth.pull (p := fun z => (z, x)) (smooth_id.prodMk smooth_const)
  have hb := regular_tangentBundle (a.filling .old) (n := ⊤)
  rw [Bundle.pull_pull, show (Prod.snd ∘ fun z : ℝ => (z, x)) = fun _ => x from rfl,
    Bundle.pull_const _ ((hb.hom hb) x).self] at h
  have hsm : Smooth ⊤ (fun t => g.transFrame t x) := h
  have hd : Continuous fun t => (g.transFrame t x).det :=
    ContinuousLinearMap.continuous_det.comp hsm.continuous
  have hn : 0 ≤ (g.transFrame 1 x).det := by
    rw [g.trans_one]
    change 0 ≤ LinearMap.det LinearMap.id
    simp
  by_contra! hz
  obtain ⟨t, _, he⟩ := isPreconnected_univ.intermediate_value
    (mem_univ z) (mem_univ 1) hd.continuousOn ⟨hz, hn⟩
  exact Fredholm.LinearOrientation.det_ne_zero_iff_bijective.mpr
    (g.trans_iso t x).isInvertible.bijective he

def path (θ : Solder (a.filling .old) E4) (z : ℝ) : Solder (a.filling .old) E4 :=
  fun x => θ x ∘L g.transFrame z x

theorem path_one (θ) : path g θ 1 = θ := by
  funext x
  rw [path, g.trans_one, ContinuousLinearMap.comp_id]

variable {θ : Solder (a.filling .old) E4} {P : Bundle (a.filling .old) SO4}

theorem path_metric (h : θ.metric = (g.b₂ 1).g) (z) :
    (path g θ z).metric = (g.b₂ z).g := by
  funext x
  ext u v
  rw [← (g.trans_iso z x).map, ← h]
  rfl

theorem path_orient (h : P.SmoothSolder ⊤ θ) (z) :
    (path g θ z).orient = θ.orient := by
  funext x
  apply (Solder.orient_eq_iff ..).mpr
  exact ((θ.pos_orient (h x).isInvertible).comp (trans_pos g z x _)).cmap_eq

theorem path_smooth (h : P.SmoothSolder ⊤ θ) : P.SolderFamily ⊤ (path g θ) := by
  intro z x
  refine ⟨?_, .of_forall fun y =>
    (h y.2).isInvertible.comp (g.trans_iso y.1 y.2).isInvertible⟩
  have hθ := (Solder.RegularFamilyWithin.const (p := z) (h x)).smoothSectionWithin
  have ht := g.trans_smooth (z, x)
  rw [← Bundle.hom_pull] at hθ ht ⊢
  exact hθ.clm_comp ht

theorem path_cap (ha : a.Compatible)
    {k : DiskBundle → SO4}
    (h : (θ.pull (a.glue .old).right).rotate k = DiskBundle.coframe .old) (z) :
    ((path g θ z).pull (a.glue .old).right).rotate k = g.capFrame z := by
  funext x
  let j := (a.glue .old).right
  have hi : (diff j x).IsInvertible :=
    (ha.right .old x (mem_univ _)).isInvertible
  rw [g.cap_eq z x, ← h]
  refine ContinuousLinearMap.ext fun v => ?_
  change _ = SO4.mat (k x) (θ (j x) (diff j x ((diff j x).inverse _)))
  rw [hi.self_apply_inverse]
  rfl

end SolderPath

-- Extend the equations along the deformation path.
theorem extend {s : CountTransfer} (ok : s.Compatible) (g : InitialCapMatching s.toPairedFillings)
    {bE : HybridGeometry s.exterior} {bₙ : HybridGeometry (s.filling .new)} {t : ℝ → ℝ} (ht : Smooth ⊤ t)
    (hE : bE.AssociatedEquation s.exteriorOrientation s.exteriorBundle.bundle s.exteriorEquation B (t 1))
    (h₂ : (g.b₂ 1).AssociatedEquation (s.orientation .old) (s.rotationBundle .old).bundle (s.equation .old) B (t 1))
    (hₙ : bₙ.AssociatedEquation (s.orientation .new) (s.rotationBundle .new).bundle (s.equation .new) B (t 1)) :
    Nonempty (SurgeryFamily s g bE bₙ B t) := by
  let P := (s.rotationBundle .old).bundle
  let θ := (s.equation .old).solderForm
  have hp := (ok.rotationBundle .old).regular_bundle
  have hθ : P.SmoothSolder ⊤ θ := fun x => h₂.good.solder x (mem_univ _)
  have hsm := path_smooth g hθ
  have hg := path_metric g h₂.metric
  have ho := fun z => (path_orient g hθ z).trans h₂.orient
  refine ⟨⟨_, g.good.evolve hp hsm hg ho B ht, ?_, ?_, ?_, h₂, hE, hₙ⟩⟩
  · intro z
    exact (g.good.good z).associatedEquation hp (fun x => Solder.RegularFamilyWithin.regularWithin (hsm z x))
      (hg z) (ho z) B (t z)
  · rw [path_one]
    exact h₂.equation.symm
  · intro z
    exact path_cap g ok.fillings (congrArg Equation.solderForm (ok.equation_on_cap .old)) z

end CapReplacement

open CapReplacement in
public theorem exists_surgeryFamily {a : PairedFillings} (ha : a.Compatible)
    (g : InitialCapMatching a)
    {bE : HybridGeometry a.exterior} {bₙ : HybridGeometry (a.filling .new)}
    (he : TerminalCapMatching a (g.b₂ 1) bE bₙ) (B : ℝ)
    {t : ℝ → ℝ} (ht : Smooth ⊤ t)
    (clamp : Equation a.exterior → Bundle a.exterior SpinGaugeGroup → Configuration a.exterior → ℝ) :
    ∃ (s : CountTransfer) (h : a = s.toPairedFillings),
      s.Compatible ∧
      s.clamp = (h ▸ clamp : Equation s.exterior → Bundle s.exterior SpinGaugeGroup → Configuration s.exterior → ℝ) s.exteriorEquation ∧
      Nonempty (SurgeryFamily s (h ▸ g) (h ▸ bE) (h ▸ bₙ) B t) := by
  let b : ∀ p, HybridGeometry (a.filling p)
    | .old => g.b₂ 1
    | .new => bₙ
  have hb : ∀ p, CompatibleGeometries a p bE (b p)
    | .old => ⟨g.good.good 1, he.left₂, g.right, g.tube⟩
    | .new => ⟨he.surgeryData_regular, he.matchesNewExterior, he.matchesNewCap, he.matchesNewTube⟩
  obtain ⟨f, ok, hc, hE, hs⟩ := exists_fields ha he.exteriorData_regular hb B (t 1) clamp
  exact ⟨f.countTransfer, rfl, ok, hc,
    CapReplacement.extend ok g ht hE (hs .old) (hs .new)⟩

end Yamabe.Localization

end

end OAI

module

public import OAI.Yamabe.Surgery.ReferenceGeometry
public import OAI.Yamabe.Surgery.ReferenceCoordinatesData
public import OAI.Yamabe.Surgery.ArcTorus.Manifold
import Mathlib.Analysis.Calculus.ContDiff.Basic
import OAI.Yamabe.Surgery.ReferenceCoordinates
import OAI.Yamabe.Monopole.AlmostKahlerValidMetric
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Surgery.ArcTorus.ReferenceGeometry
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.Hardy.SignPropagation
import OAI.Yamabe.Surgery.SectorEstimates.VolumeAndSobolev
import OAI.Yamabe.Surgery.CalibrationPullback
import OAI.Yamabe.Surgery.CalibrationValid
import OAI.Yamabe.Surgery.CoframePairIdentities
import OAI.Yamabe.Surgery.CoframeRegularity
import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCollar
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Fredholm.VolumeForm

namespace OAI

/-! The almost-Kähler geometry after arc surgery gives the reference bounds for drilling. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Surgery.ReferenceConstruction

open scoped Yamabe.NormedInstances

/-!
## Global regularity

The unsigned data supply a nowhere-vanishing volume form varying jointly
smoothly. Choose an orientation consistent with this family. Then pass
straight to twisted almost Kähler-validity and HybridGeometry purity.
-/

section Base

open Manifolds Filter Topology ArcTorus

venue X (Rn 4)
variable {B C η S R r : ℝ} {cap : ExceptionalChart X} (P : InitialReference B C η S R r cap)

open _root_.OAI.Yamabe.Localization

def base (D : ℝ) : HybridGeometry X :=
  HybridGeometry.pure (fun x => (P.geometry D x).metric) (fun x => (P.geometry D x).almostKahler)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] in
theorem cut (D : ℝ) :
    HardyCutoff P.ι P.wall P.d (base P D).g (fun x => ((base P D).kahlerData x).axis) C := by
  have eq : (fun x => ((base P D).kahlerData x).axis) = fun x => (P.geometry D x).axis :=
    funext fun x => (P.regularity D x).rep.axis_ak
  rw [eq]
  exact P.hardy D

structure Oriented (o : Orientation X) : Prop where
  orientation : o.Regular
  pos (D : ℝ) (x : X) : (o x).PositiveForm (P.geometry D x).volume

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem exists_oriented : ∃ o, Oriented P o := by
  obtain ⟨o, ho, hv⟩ := CalibrationClass.exists_orien (w := P.geometry) Rn.finrank isConnected_univ
    (fun D _ => P.regularity D) (fun D _ => P.volume D)
  exact ⟨o, ho, fun D => hv D trivial⟩

variable {P} {o : Orientation X}

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem Oriented.good (h : Oriented P o) : HybridGeometry.RegularFamily o (base P) := by
  intro D x
  have v := (P.regularity D x).fvalid Rn.finrank (h.orientation _ trivial) (h.pos D x)
  exact ⟨v.metric, smoothAt_const, fun _ => v⟩

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem Oriented.bound (h : Oriented P o) (D : ℝ) : (base P D).Bound B C :=
  HybridGeometry.bound_pure (h.good.good D).g (fun x => (P.bound D x).ak)

end Base

/-! ## Symmetries of the exceptional corner coordinates -/

section Differential

open Manifolds Filter Topology CornerCoord

/-- Linear chart expression. -/
lemma linear
    {X E Y F : Type} [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Unparameterized X] [RegularModel X ⊤]
    [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [RegularModel Y ⊤] [Boundaryless Y]
    (f : X → Y) (x : X) (L : E →L[ℝ] F)
    (center : L (coord x x) = coord (f x) (f x))
    (through : ∀ v, f (inverseCoord x v) = inverseCoord (f x) (L v)) :
    SmoothAt ⊤ f x ∧ diff f x = L := by
  have hb : leafTarget (f x) ∈ 𝓝 (L (coord x x)) := center.symm ▸ Boundaryless.inside _
  constructor
  · have hc : SmoothAt ⊤ (L ∘ coord x) x :=
      (Smooth.of_contDiff L.contDiff).comp_smoothAt (smoothAt_coord_self x)
    refine (((smoothWithin_inverseCoord (n := ⊤) (f x)).smoothAt (Boundaryless.inside _)).comp_of_eq
      hc center).congr_of_eventuallyEq ?_
    filter_upwards [(RegularModel.isOpen (n := ⊤) x).mem_nhds (RegularModel.mem (n := ⊤) x)] with y hy
    exact (congrArg f (inverseCoord_coord_plain hy)).symm.trans (through _)
  · apply diffWithin_eq (uniqueDiffOnLeaves_univ x trivial)
    apply HasFDerivAt.hasFDerivWithinAt
    apply L.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [L.continuous.continuousAt hb] with v hv
    exact (congrArg (coord _) (through v)).trans (coord_inverseCoord hv)

lemma center_circle (x : UnitAddCircle) : coord x x = 0 := by
  simp [coord_circle]

lemma center_corner (x : CornerCoord) :
    coord x x = ((x.1.1, 0), (x.2.1, 0)) :=
  Prod.ext (Prod.ext rfl (center_circle _)) (Prod.ext rfl (center_circle _))

theorem diff_rectangularCoordinates (z : AmbientCapPoint) (v : ℂ × ℝ × ℝ) :
    diff rectangularCoordinates z v = ((v.1.re, v.2.1), (v.1.im, v.2.2)) := by
  let c := ContinuousLinearMap.fst ℝ ℂ (ℝ × ℝ)
  let p := ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ)
  let L : TangentFiber AmbientCapPoint →L[ℝ] TangentFiber CornerCoord :=
    ((Complex.reCLM ∘L c).prod (ContinuousLinearMap.fst ℝ _ _ ∘L p)).prod
      ((Complex.imCLM ∘L c).prod (ContinuousLinearMap.snd ℝ _ _ ∘L p))
  rw [(linear rectangularCoordinates z L ?_ (fun _ => rfl)).2]
  · rfl
  · rfl

local notation "G" => ℝ × ℝ

def halfMirror : (G) →L[ℝ] (G) :=
  (-(ContinuousLinearMap.id ℝ ℝ)).prodMap (ContinuousLinearMap.id ℝ ℝ)

theorem deck_rule (x : CornerCoord) :
    SmoothAt ⊤ deck x ∧ diff deck x = halfMirror.prodMap halfMirror := by
  apply linear
  · rw [center_corner, center_corner]
    rfl
  · intro v
    exact Prod.ext rfl (Prod.ext rfl
      (add_assoc (v.2.2 : UnitAddCircle) x.2.2 ((1/2 : ℝ) : UnitAddCircle)))

def rotate (x : CornerCoord) : CornerCoord :=
  (x.2, (-x.1.1, -x.1.2))

theorem rotate_rule (x : CornerCoord) :
    SmoothAt ⊤ rotate x ∧ diff rotate x =
      ((ContinuousLinearMap.id ℝ (G)).prodMap (-(ContinuousLinearMap.id ℝ (G)))) ∘L
        (ContinuousLinearEquiv.prodComm ℝ (G) (G)).toContinuousLinearMap := by
  apply linear
  · rw [center_corner, center_corner]
    exact Prod.ext rfl (Prod.ext rfl neg_zero)
  · intro v
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change -(v.1.2 + x.1.2) = ↑(-v.1.2) + -x.1.2
    rw [neg_add, AddCircle.coe_neg]

end Differential

/-! ## Symmetries of the rectangular pin -/

section Symmetry

open Manifolds CornerCoord

def rect (s : ℝ) (z : CornerCoord) : SignedCalibration (TangentFiber CornerCoord) :=
  SurfaceCalibration.prod (ProductGeometry.pinchedCollar s z.1.1) (ProductGeometry.pinchedCollar s z.2.1)

variable (s : ℝ)

theorem mirror_pinchedCollar (p : ℝ) :
    SurfaceCalibration.pull halfMirror (ProductGeometry.pinchedCollar s (-p)) = (ProductGeometry.pinchedCollar s p).flip :=
  (ProductGeometry.pinchedCollar_symm p (.inr rfl) (fun v => by
    rw [neg_smul, one_smul, neg_neg]; rfl)).trans (SurfaceCalibration.signed_neg_one _)

theorem deck_rect (z : CornerCoord) :
    SignedCalibration.pull (diff deck z) (rect s (deck z)) = (rect s z).flip := by
  rw [(deck_rule z).2, rect, rect, SurfaceCalibration.pull_prodMap, SurfaceCalibration.flip_prod]
  exact congrArg₂ SurfaceCalibration.prod (mirror_pinchedCollar s _) (mirror_pinchedCollar s _)

theorem turn_pinchedCollar (p : ℝ) :
    SurfaceCalibration.pull (-(ContinuousLinearMap.id ℝ _)) (ProductGeometry.pinchedCollar s (-p)) = ProductGeometry.pinchedCollar s p :=
  (ProductGeometry.pinchedCollar_symm p (.inl rfl) (fun v => by
    rw [one_smul]; rfl)).trans (SurfaceCalibration.signed_one _)

theorem rotate_rect (z : CornerCoord) :
    SignedCalibration.pull (diff rotate z) (rect s (rotate z)) = rect s z := by
  rw [(rotate_rule z).2, rect, rect, SignedCalibration.pull_comp, SurfaceCalibration.pull_prodMap,
    SurfaceCalibration.pull_prod_swap, SurfaceCalibration.pull_id]
  exact congrArg₂ SurfaceCalibration.prod (turn_pinchedCollar s _) rfl

open DevelopedSector in
theorem rect_dev {p : DevelopedSector} (hp : p.fan = 4) (z : CornerCoord) :
    SmoothAt ⊤ p.develop z ∧
    CalibrationClass.pull (diff p.develop z) (rect s (p.develop z)).forgetSign = (rect s z).forgetSign := by
  rcases exceptional_cases p hp with rfl|rfl|rfl|rfl
  · rw [show (first 4).develop = id from funext (develop_first _)]
    rw [diff_id, CalibrationClass.pull_id]
    exact ⟨smoothAt_id, rfl⟩
  · rw [show (first 4).next.develop = rotate from funext develop_exceptional]
    rw [← SignedCalibration.forgetSign_pull, rotate_rect]
    exact ⟨(rotate_rule z).1, rfl⟩
  · rw [funext develop_extra0]
    rw [← SignedCalibration.forgetSign_pull, deck_rect, SignedCalibration.forgetSign_flip]
    exact ⟨(deck_rule z).1, rfl⟩
  · rw [show extra1.develop = rotate ∘ deck from
      funext (fun x => develop_exceptional (deck x))]
    have hr := (rotate_rule (deck z)).1
    have hd := (deck_rule z).1
    refine ⟨hr.comp hd, ?_⟩
    rw [diff_comp (hr.of_le le_top) (hd.of_le le_top), Function.comp_apply,
      ← SignedCalibration.forgetSign_pull, SignedCalibration.pull_comp, rotate_rect, deck_rect, SignedCalibration.forgetSign_flip]

/-- The normal bounds used to bridge the corner sectors. -/
theorem rect_bound (hs : 0 < s) (z : CornerCoord) :
    s ^ 2 * (rect s z).forgetSign.metric ((1,0),0) ((1,0),0) ≤ 1600 ∧
    s ^ 2 * (rect s z).forgetSign.metric (0,(1,0)) (0,(1,0)) ≤ 1600 := by
  have cost (p : ℝ) : s ^ 2 * (ProductGeometry.pinchedCollar s p).metric (1,0) (1,0) ≤ 1600 := by
    simp only [ProductGeometry.pinchedCollar_g hs, mul_one, mul_zero, add_zero]
    rw [mul_comm, ToricCorner.ExceptionalProfile.U, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
    exact ToricCorner.ExceptionalProfile.j_le _
  have split (a b : ℝ × ℝ) : (rect s z).forgetSign.metric (a,b) (a,b) =
      (ProductGeometry.pinchedCollar s z.1.1).metric a a + (ProductGeometry.pinchedCollar s z.2.1).metric b b := rfl
  simp only [split, map_zero, add_zero, zero_add]
  exact ⟨cost _, cost _⟩

end Symmetry

/-!
## Across the seams

A petal is a quadrant-sector on the double cover at the exceptional corner.
At any point one of these sectors develops into quadrant data covered
by the metric formula `InitialReference.exceptional`. Changes of sheet preserve the pin up
to sign. We thereby extend the rectangular formula right across a small
box of scale independent of R.
-/

section Plot

open Manifolds Filter Topology ArcTorus

venue X (Rn 4)
variable {B C η S R r : ℝ} {cap : ExceptionalChart X} (P : InitialReference B C η S R r cap)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] in
theorem bridge (D : ℝ) :
    ExceptionalHardyBound P.ι (fun x => (P.geometry D x).metric) R 1600 r := by
  intro s hs z hp hq
  let plot := cutMap P.ι ∘ BlockPoint.sectorMap s
  have e : CalibrationClass.pullFamily plot P.geometry D z = (rect (ToricCorner.thin R 1) z).forgetSign :=
    (P.exceptional D hs hp hq).2
  have h := rect_bound (ToricCorner.thin R 1) (ToricCorner.thin_pos ..) z
  rw [← e, CalibrationClass.pullFamily, CalibrationClass.pullField, CalibrationClass.g_pull] at h
  exact h

open CornerCoord BlockPoint

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem cap_eq (D : ℝ) (z : CornerCoord)
    (hz : z ∈ box r) (hz' : z ∈ box exceptionalChart.width) :
    CalibrationClass.pullFamily cap P.geometry D z = (rect (ToricCorner.thin R 1) z).forgetSign := by
  obtain ⟨p, hp, hq⟩ := DevelopedSector.exists_quadrant 4 z
  let plot := cutMap P.ι ∘ sectorMap p.sector
  have germ : cap.map =ᶠ[𝓝 z] plot ∘ p.develop := by
    filter_upwards [(isOpen_box _).mem_nhds hz, (isOpen_box _).mem_nhds hz'] with y hy hy'
    rw [← P.exc_mark hy, exceptionalChart_apply_all hp hy']
    rfl
  have small := (DevelopedSector.develop_mem_box hp).mpr hz
  obtain ⟨away, e⟩ := P.exceptional D (s := p.sector) hp (z := p.develop z)
    ⟨hq.1, (le_abs_self _).trans_lt small.1⟩ ⟨hq.2, (le_abs_self _).trans_lt small.2⟩
  have smooth : LocalDiffeomorphismAt ⊤ plot (p.develop z) := by
    have hd := box_mono exceptionalChart_width_le ((DevelopedSector.develop_mem_box hp).mpr hz')
    have hc := (sectorMap_mem_core p.sector hd).mpr hq
    exact ((P.hardy D).la hc away).comp (localDiffeomorphismAt_sectorMap p.sector hd)
  obtain ⟨dev, symm⟩ := rect_dev (ToricCorner.thin R 1) hp z
  rw [CalibrationClass.pullFamily_congr germ, CalibrationClass.pullFamily_comp smooth.smoothAt dev]
  exact (congrArg (CalibrationClass.pull (diff p.develop z)) e).trans symm

end Plot

/-! ## The rectangular profile as a drill input -/

section Profile
open ToricCorner.ExceptionalProfile

/-- Drill cap profile after momentum dilation. -/
def profile : Drilling.CornerProfile where
  angularLength z := (Real.sqrt (j z))⁻¹
  weightProfile z := weight z.re * weight z.im
  H0_pos z := inv_pos.mpr (Real.sqrt_pos_of_pos (j_pos z))
  H0_even z := by rw [j_neg]
  H0_smooth := (j_contDiff.sqrt (fun z => (j_pos z).ne')).inv
    (fun z => (Real.sqrt_pos_of_pos (j_pos z)).ne')
  H0_core z hz := by
    rw [j_flat hz, show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_div]
  H0_tail := ⟨1, fun z hz => by
    rw [j_tail hz, Real.sqrt_inv, Real.sqrt_sq_eq_abs, inv_inv]⟩
  q0_pos z := mul_pos (weight_pos _) (weight_pos _)
  q0_even z := by simp [weight_neg]
  q0_smooth := (weight_contDiff.comp Complex.reCLM.contDiff).mul
    (weight_contDiff.comp Complex.imCLM.contDiff)

theorem profile_q (R : ℝ) (z : ℂ) :
    profile.scaledWeight R z =
      weight (z.re / Real.exp (-R)) * weight (z.im / Real.exp (-R)) := by
  simp only [Drilling.CornerProfile.scaledWeight, profile, Complex.div_ofReal_re, Complex.div_ofReal_im]

theorem profile_H (R x : ℝ) :
    profile.scaledLength R x = (Real.sqrt (U (Real.exp (-R)) x))⁻¹ := by
  rw [U, Real.sqrt_div (j_pos _).le, Real.sqrt_sq (Real.exp_pos _).le, inv_div]
  rfl

end Profile

section Frame

open Manifolds ToricCorner

def left (s : ℝ) : Form CornerCoord ℂ 1 :=
  fun z => Alternating.pull (ContinuousLinearMap.fst ℝ _ _)
    (ProductGeometry.Profile.frame (ExceptionalProfile.U s) z.1.1)

def right (s : ℝ) : Form CornerCoord ℂ 1 :=
  fun z => Alternating.pull (ContinuousLinearMap.snd ℝ _ _)
    (ProductGeometry.Profile.frame (ExceptionalProfile.U s) z.2.1)

def pot : Form CornerCoord ℝ 1 :=
  fun z =>
    Alternating.pull (ContinuousLinearMap.fst ℝ _ _) (z.1.1 • ProductGeometry.Cyl.dt) +
    Alternating.pull (ContinuousLinearMap.snd ℝ _ _) (z.2.1 • ProductGeometry.Cyl.dt)

lemma eval (s p : ℝ) (v : ℝ × ℝ) :
    (ProductGeometry.Profile.frame (ExceptionalProfile.U s) p).to1 v =
      ⟨Real.sqrt (ExceptionalProfile.U s p) * v.1, (Real.sqrt (ExceptionalProfile.U s p))⁻¹ * v.2⟩ := by
  rw [Alternating.to1_apply, ProductGeometry.Profile.frame, complexPair_apply]
  rfl

lemma pull_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Form CornerCoord F 1) (z : AmbientCapPoint) :
    pullForm rectangularCoordinates a z = Alternating.pull (diff rectangularCoordinates z) (a (rectangularCoordinates z)) := rfl

lemma wedge_eq (R : ℝ) :
    profile.wedge R = (fun z =>
      mkQuad (pullForm rectangularCoordinates (left (thin R 1)) z)
             (pullForm rectangularCoordinates (right (thin R 1)) z)) := by
  funext z
  apply ContinuousLinearMap.ext
  intro v
  rw [Drilling.CornerProfile.wedge_apply, profile_H, profile_H,
    div_eq_inv_mul, div_eq_inv_mul, inv_inv, inv_inv,
    pull_eq, pull_eq, mkQuad_pull, ContinuousLinearMap.comp_apply, diff_rectangularCoordinates,
    mkQuad_apply]
  simp only [left, right, Alternating.to1_pull, ContinuousLinearMap.comp_apply, eval,
    thin, neg_one_mul]
  rfl

lemma alpha_eq : Drilling.CornerProfile.alpha = pullForm rectangularCoordinates pot := by
  funext z
  ext v
  rw [Drilling.CornerProfile.alpha_apply, pull_eq, Alternating.pull_apply]
  simp only [diff_rectangularCoordinates]
  rfl

lemma rect_q (R : ℝ) (z : AmbientCapPoint) :
    (rect (thin R 1) (rectangularCoordinates z)).forgetSign.weight = profile.scaledWeight R z.1 := by
  change (ProductGeometry.pinchedCollar _ z.1.re).weight * (ProductGeometry.pinchedCollar _ z.1.im).weight = _
  rw [ProductGeometry.pinchedCollar_q (thin_pos ..), ProductGeometry.pinchedCollar_q (thin_pos ..), profile_q, thin, neg_one_mul]

lemma frame (R D : ℝ) (w : CornerCoord) :
    SignedCalibration.LocalFrame (fun _ => rect (thin R 1))
      (fun _ => left (thin R 1)) (fun _ => right (thin R 1))
      (fun _ => pot) D w := by
  have h := SurfaceCalibration.LocalFrame.prod (x := w)
    (ProductGeometry.pinchedCollar_shows (thin_pos R 1) D)
    (ProductGeometry.pinchedCollar_shows (thin_pos R 1) D)
  exact h

end Frame

/-!
## The corner in raw coordinates

Pass the rectangular pin presentation to twisted almost Kähler, in raw coordinates.
-/

section Corner

open Manifolds Filter Topology ArcTorus

venue X (Rn 4)
variable {B C η S R r : ℝ} {cap : ExceptionalChart X} (P : InitialReference B C η S R r cap)

open Fredholm

def radius (r : ℝ) : ℝ := min r exceptionalChart.width

include P in
omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] in
theorem small : radius r ≤ cap.width := (min_le_left ..).trans P.small

include P in
omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] in
theorem cornerChart_radius (hr : 0 < radius r) : Drilling.DoubleCornerChart (radius r) cap.raw where
  pos := hr
  fiber v w hv hw := (ExceptionalChart.cornerChart cap).fiber v w (hv.trans_le (small P)) (hw.trans_le (small P))
  la w hw := (ExceptionalChart.cornerChart cap).la w (hw.trans_le (small P))

def data (R : ℝ) : AmbientCapPoint → SignedCalibration (TangentFiber AmbientCapPoint) :=
  SignedCalibration.pullField rectangularCoordinates (rect (ToricCorner.thin R 1))

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem raw_eq (D : ℝ) {z : AmbientCapPoint} (hz : ‖z.1‖ < radius r) :
    (P.geometry D (cap.raw z)).pull (diff cap.raw z) = (data R z).forgetSign := by
  have e := cap_eq P D (rectangularCoordinates z)
    (in_box (hz.trans_le (min_le_left ..))) (in_box (hz.trans_le (min_le_right ..)))
  have hs := (cap.la (in_box (hz.trans_le (small P)))).smoothAt
  exact (CalibrationClass.pullFamily_comp hs localDiffeomorphismAt_rectangularCoordinates.smoothAt P.geometry D).trans (congrArg (CalibrationClass.pull _) e)

variable {P} {o : Orientation X}

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem Oriented.corner (h : Oriented P o) (D : ℝ) :
    profile.LocalModel (radius r) R cap.raw o (base P D) where
  presents z hz := by
    have la := (ExceptionalChart.cornerChart cap).la z (hz.trans_le (small P))
    have iso : (diff cap.raw z).IsInvertible :=
      ⟨(la.of_le le_top).diffEquiv, rfl⟩
    -- TwistedAlmostKahler-valid in these coordinates; gives finrank and orientation continuity.
    have ok := ((h.good D (cap.raw z)).almostKahler (show (0:ℝ) < 1 from zero_lt_one)).slice.pull
      la.smoothAt iso
    have pos : (o.pull cap.raw z).PositiveForm (data R z).volume := by
      rw [← SignedCalibration.volume_forgetSign, ← raw_eq P D hz, CalibrationClass.volume_pull]
      exact (h.pos D _).pull (LinearOrientation.pos_cmap_symm _ (la.of_le le_top).diff_bijective)
    -- This specific frame presents, giving the connection information too.
    have present := (((frame R D _).pullFamily (localDiffeomorphismAt_rectangularCoordinates (z := z)).smoothAt).framePresentation_of_localFrame
      ok.finrank ok.orient pos).slice
    rw [wedge_eq, alpha_eq]
    have openBox : ∀ᶠ y in 𝓝 z, ‖y.1‖ < radius r :=
      (isOpen_lt continuous_fst.norm continuous_const).mem_nhds hz
    refine present.congr .rfl ?_ ?_
    · filter_upwards [openBox] with y hy
      have e := congrArg CalibrationClass.metric (raw_eq P D hy)
      rw [CalibrationClass.g_pull] at e
      exact e
    · filter_upwards [openBox] with y hy
      have e := congrArg CalibrationClass.almostKahler (raw_eq P D hy)
      rw [CalibrationClass.almostKahler_pull] at e
      exact e
  weight z hz := by
    have e := congrArg CalibrationClass.weight (raw_eq P D hz)
    rw [CalibrationClass.q_pull] at e
    exact e.trans (rect_q R z)
  full _ _ := rfl

end Corner

/-! ## Sector estimates to Energy -/

section Energy

open Manifolds _root_.OAI.Yamabe.Localization Monopole Set MeasureTheory

venues X E
variable [Boundaryless X]

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] in
/-- In a pure calibration, convert the sign and ramp conditions. -/
theorem strong {η C R D ε maxDepth : ℝ} {b : HybridGeometry X}
    (hpure : ∀ x, b.σ x = 1)
    (hvol : b.g.volumeMeasure.real univ = Energy.volumeTarget)
    (hsign : SignInequality b.g univ (fun x => (b.kahlerData x).axis) C (Real.exp (-D * R)))
    (hramp : HasTransitionBounds b.g {x | η < (TwistedAlmostKahler.torsion (b.g x) (b.kahlerData x)).norm} R D maxDepth ε) :
    let guard := Real.exp (-D * R)
    let slack := Real.exp (-ε * R)
    b.GeometricEstimates η C guard slack ∧
    (D = maxDepth → b.FullyCalibrated η C guard slack) ∧
    (D ≤ 1.99 → b.VanishingTransitionMarker η C guard slack) := by
  obtain ⟨d, r, h⟩ := hramp
  intro guard slack
  have pos : 0 < Energy.volumeTarget := by
    unfold Energy.volumeTarget; positivity
  let : IsFiniteMeasure b.g.volumeMeasure := ⟨lt_top_iff_ne_top.mpr <| by
    intro hh
    apply pos.ne
    rw [← hvol, measureReal_def, hh, ENNReal.toReal_top]⟩
  have mass : (∫ _x, (1 : ℝ) ∂b.g.volumeMeasure) = Energy.volumeTarget := by
    rw [integral_const, hvol, smul_eq_mul, mul_one]
  have chi : b.energyCutoff = fun _ => 1 := by
    funext x
    rw [HybridGeometry.energyCutoff, hpure, HybridGeometry.smoothStep, Real.smoothTransition.one_of_one_le (by norm_num), one_pow]
  have marked : b.CutoffEstimates η C guard slack d r := {
    inside := fun x _ => Boundaryless.inside x
    d_nonneg := fun x => (h.b_mem x).1
    d_integrable := Integrable.mono' (integrable_const (1 : ℝ)) h.b_meas.aestronglyMeasurable
      (.of_forall fun x => (Real.norm_of_nonneg (h.b_mem x).1).trans_le (h.b_mem x).2)
    r_mem := h.r_mem
    r_measurable := h.r_meas
    clear := fun x hx =>
      .inl ⟨hpure x, or_iff_not_imp_left.mpr fun gt =>
        (h.cover x (not_le.mp gt)).resolve_left hx.ne⟩
    mass_lo := by rw [chi, mass]; exact (half_lt_self pos).le
    mass_hi := by
      rw [chi, mass]
      exact le_add_of_nonneg_right (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    errorBound := h.cost
    transitionEstimate := h.sobolev
    signInequality := by simpa [hpure, guard] using hsign
  }
  exact ⟨⟨_, _, marked⟩,
    fun eq => ⟨hpure, mass, _, h.initial eq ▸ marked⟩,
    fun le => ⟨_, h.terminal le ▸ marked⟩⟩

end Energy

/-!
## Reference geometry geometry

The radius used is uniform in R. The constant C in the budget includes
the Hardy estimate's constant K (without charging it to B).
-/

section Exists

open Manifolds Filter _root_.OAI.Yamabe.Localization Monopole Set

venue X (Rn 4)

theorem assembly
    [CompactSpace X] [Boundaryless X]
    {B C η S r : ℝ} {cap : ExceptionalChart X}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hS : 100 ≤ S) (hr : 0 < r)
    (pre : ∀ᶠ R in atTop, Nonempty (ArcTorus.InitialReference B C η S R r cap)) :
    ∃ U : ReferenceConstants, ∀ᶠ R in atTop, ∃ o b, ReferenceGeometry o b B η U R cap.raw := by
  obtain ⟨K, _, hardy⟩ := Hardy.hardy_transfer (C' := 1600) hC (by norm_num) hr
  let U : ReferenceConstants := {
    maxDepth := 2*S
    depth := by linarith only [hS]
    bound := max B (max C K)
    one_le := hB.trans (le_max_left ..)
    slack := 0.000001
    pos := by norm_num
    slack_le := by norm_num
    radius := radius r
    radius_pos := lt_min hr exceptionalChart.pos
    profile := profile
  }
  refine ⟨U, ?_⟩
  filter_upwards [eventually_ge_atTop 0, pre, hardy, SectorEstimates.estimate (X := X) hC hS]
    with R hR hP hard ramp
  obtain ⟨P⟩ := hP
  obtain ⟨o, ho⟩ := exists_oriented P
  let b := base P
  have good (D) : (b D).Regular o := ho.good.good D
  have valid (D x) := ((good D) x).almostKahler (show (0:ℝ) < 1 from zero_lt_one)
  have transfer (D) := hard o (b D).g (b D).kahlerData P.ι P.wall P.d
    (valid D) (cut P D) (bridge P D)
  have vol (D) : (b D).g.volumeMeasure.real univ = Energy.volumeTarget := (transfer D).2
  have pure (D x) : (b D).σ x = 1 := rfl
  have sign (D) (hD : 1.01 ≤ D) : SignInequality (b D).g univ (fun x => ((b D).kahlerData x).axis)
      U.bound (Real.exp (-D * R)) :=
    (transfer D).1.mono (le_max_of_le_right (le_max_right ..))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hD]) hR))
  have brightDark (D) :
      HasTransitionBounds (b D).g {x | η < (TwistedAlmostKahler.torsion ((b D).g x) ((b D).kahlerData x)).norm}
        R D U.maxDepth U.slack :=
    ramp D _ o (b D).g (b D).kahlerData P.ι P.wall P.d (good D).g
      (valid D) (cut P D) P.depth (P.ramp D)
  have all (D) (hD : 1.01 ≤ D) := strong (pure D) (vol D) (sign D hD) (brightDark D)
  exact ⟨o, b, {
    le := le_max_left ..
    orientation := ho.orientation
    cornerChart := cornerChart_radius P U.radius_pos
    pure := pure
    good := ho.good
    bound := fun D => (ho.bound D).mono (zero_lt_one.trans_le hB) (zero_lt_one.trans_le hC)
      le_rfl (le_max_of_le_right (le_max_left ..))
    volume := vol
    strong := fun D hD => (all D hD.1).1
    initial := (all U.maxDepth (le_trans (by norm_num) U.depth)).2.1 rfl
    terminal := (all 1.01 le_rfl).2.2 (by norm_num)
    corner := ho.corner
  }⟩

end Exists

end Yamabe.Surgery.ReferenceConstruction

namespace Yamabe.Surgery

open ReferenceConstruction Filter Manifolds
open scoped Yamabe.NormedInstances

/-- The arc filling admits reference geometry satisfying the calibration and corner bounds. -/
public theorem exists_reference :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ η : ℝ, 0 < η →
      ∃ U : ReferenceConstants, ∀ᶠ R in atTop, ∃ o b,
        ReferenceGeometry o b B η U R arcFillingChart.raw := by
  obtain ⟨B, hB, h⟩ := ArcTorus.exists_initialReference
  refine ⟨B, hB, fun η hη => ?_⟩
  obtain ⟨S, hS, C, hC, r, hr, pre⟩ := h η hη
  exact assembly hB hC hS hr pre

end Yamabe.Surgery

end
end OAI

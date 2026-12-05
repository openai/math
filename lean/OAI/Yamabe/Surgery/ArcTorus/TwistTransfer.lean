module

public import OAI.Yamabe.Surgery.ArcTorus.TwistTransferData
import OAI.Yamabe.Surgery.ArcTorus.TwistReplacement
import OAI.Yamabe.Surgery.CalibrationPullback
import OAI.Yamabe.Surgery.CalibrationTorsion
import OAI.Yamabe.Surgery.CoframeBounds
import OAI.Yamabe.Surgery.CoframeRegularity
import OAI.Yamabe.Surgery.CoframeWedgeGeometry
import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCollar
import OAI.Yamabe.Surgery.ProductGeometry.TwistCutoff
import OAI.Yamabe.Surgery.ProductGeometry.DehnTwistSpin
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

/-! Transport a signed calibration across arc torus surgery by filling a thin strip. -/

set_option autoImplicit false

namespace Yamabe.Surgery.ArcTorus.Twist

open Yamabe.Manifolds Set Filter Topology

/-!
## Strip data

Timing and zones of the modification. The wall is at height v.
The patch on which the geometry is modified lies strictly within
the plateau zone. It ends precisely at v; the jump doesn't move
any point of the patch (including points on the wall).
-/

noncomputable section
open ToricCorner
open scoped ContDiff

structure Strip (w S R : ℝ) where
  a : ℝ
  v : ℝ
  b : ℝ → ℝ
  hw : 0 < w
  hv : v ∈ Ioo 0 (w / 2)
  ha : a < v
  lo : thin R (0.3*S) < a
  hi : v < thin R (0.2*S)
  wall : v = thin R (0.25*S)
  smooth : ContDiff ℝ ∞ b
  range (u) : b u ∈ Icc 0 1
  below {u} (hu : u ≤ a) : b u = 0 ∧ deriv b u = 0
  above {u} (hu : v ≤ u) : b u = 1 ∧ deriv b u = 0

namespace Strip

variable {w S R : ℝ} (s : Strip w S R) {z : Coord}

theorem exists_slow (hw : 0 < w) (hS : 0 < S) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∃ s : Strip w S R, ∀ u, |u * deriv s.b u| ≤ δ := by
  have hab : 0.25*S < 0.28*S := by linarith
  have ht := (tendsto_thin (show 0 < 0.25*S by positivity)).eventually
    (gt_mem_nhds (show 0 < w / 2 by positivity))
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht, ProductGeometry.DehnTwist.eventually_twistCutoff hab hδ]
    with R hR hv hslow
  let f := ProductGeometry.DehnTwist.twistCutoff R (0.25*S) (0.28*S)
  let b := fun u => 1 - f u
  have hd (u) : deriv b u = -(deriv f u) := deriv_const_sub _
  refine ⟨{
      a := thin R (0.28*S)
      v := thin R (0.25*S)
      b := b
      hw := hw
      hv := ⟨thin_pos _ _, hv⟩
      ha := thin_strictAnti hR hab
      lo := thin_strictAnti hR (by linarith)
      hi := thin_strictAnti hR (by linarith)
      wall := rfl
      smooth := contDiff_const.sub (ProductGeometry.DehnTwist.twistCutoff_smooth hR hab)
      range := ?_
      below := ?_
      above := ?_
    }, ?_⟩
  · intro u
    obtain ⟨h₁, h₂⟩ : f u ∈ Icc 0 1 := ProductGeometry.DehnTwist.twistCutoff_mem _ _ _ _
    exact ⟨sub_nonneg.mpr h₂, sub_le_self _ h₁⟩
  · intro u hu
    have h : f =ᶠ[𝓝 u] fun _ => 1 := ProductGeometry.DehnTwist.twistCutoff_one hR hab hu
    exact ⟨sub_eq_zero.mpr h.eq_of_nhds.symm, by rw [hd, h.deriv_eq, deriv_const, neg_zero]⟩
  · intro u hu
    have h : f =ᶠ[𝓝 u] fun _ => 0 := ProductGeometry.DehnTwist.twistCutoff_zero hR hab hu
    exact ⟨by simp [b, h.eq_of_nhds], by rw [hd, h.deriv_eq, deriv_const, neg_zero]⟩
  · intro u
    change |u * deriv b u| ≤ δ
    rw [hd, mul_neg, abs_neg]
    exact hslow u

def patch : Set Coord := {z | |z.1.1| ≤ w/8 ∧ z.2.1 ∈ Icc s.a s.v}
def cut : Set Coord := {z | |z.1.1| ≤ w/8 ∧ z.2.1 = s.v}

theorem cut_patch : s.cut ⊆ s.patch :=
  fun _ hz => ⟨hz.1, by rw [hz.2]; exact right_mem_Icc.mpr s.ha.le⟩

theorem patch_pos (hz : z ∈ s.patch) : 0 < z.2.1 :=
  ((thin_pos _ _).trans s.lo).trans_le hz.2.1

theorem patch_tubeDomain : s.patch ⊆ tubeDomain w := by
  intro z hz
  refine ⟨hz.1.trans_lt (by linarith [s.hw]), ?_⟩
  rw [abs_of_pos (s.patch_pos hz)]
  exact hz.2.2.trans_lt (by linarith [s.hw, s.hv.2])

theorem patch_nhds (hz : z ∈ s.patch) :
    ∀ᶠ y in 𝓝 z, y ∈ tubeDomain w ∧ y.2.1 ∈ Icc (thin R (0.3*S)) (thin R (0.2*S)) :=
  ((tubeDomain_open w).eventually_mem (s.patch_tubeDomain hz)).and
    (continuous_snd.fst.continuousAt.eventually
      (Icc_mem_nhds (s.lo.trans_le hz.2.1) (hz.2.2.trans_lt s.hi)))

theorem patch_compact : IsCompact s.patch := by
  rw [show s.patch = (Icc (-(w/8)) (w/8) ×ˢ univ) ×ˢ (Icc s.a s.v ×ˢ univ) by
        ext; simp [patch, abs_le]]
  exact (isCompact_Icc.prod isCompact_univ).prod (isCompact_Icc.prod isCompact_univ)

theorem cut_compact : IsCompact s.cut := by
  rw [show s.cut = (Icc (-(w/8)) (w/8) ×ˢ univ) ×ˢ ({s.v} ×ˢ univ) by
        ext; simp [cut, abs_le]]
  exact (isCompact_Icc.prod isCompact_univ).prod (isCompact_singleton.prod isCompact_univ)

abbrev jump : Coord → Coord := MeridianTwist.jump w s.v

theorem jump_patch (hz : z ∈ s.patch) : s.jump z = z :=
  MeridianTwist.jump_of_le _ hz.2.2

theorem jump_trivial (hz : z ∉ s.cut) (hu : z.2.1 ≤ s.v) : s.jump =ᶠ[𝓝 z] id := by
  apply MeridianTwist.jump_trivial s.hw
  rcases hu.lt_or_eq with h|h
  · exact .inl h
  · have hp : w/8 < |z.1.1| := not_le.mp fun hp => hz ⟨hp, h⟩
    exact .inr (by linarith [s.hw])

theorem off_patch (hz : z ∉ s.patch) (hu : z.2.1 ≤ s.v) :
    (s.b z.2.1 = 0 ∧ deriv s.b z.2.1 = 0) ∨
    (deriv (MeridianTwist.gain w) z.1.1 = 0 ∧ MeridianTwist.phase w z.1.1 = 0) := by
  rcases le_total z.2.1 s.a with h | h
  · exact .inl (s.below h)
  · have hp : w/8 < |z.1.1| := not_le.mp fun hp => hz ⟨hp, h, hu⟩
    exact .inr (MeridianTwist.gain_far s.hw (by linarith [s.hw])).2

end Strip

end

/-!
## Discontinuous matching

`Match.t` is the new tube `j ∘ e ∘ twist`. `Match.i` is the modified
bijection ι.
-/

section
variable {X Y : Type} [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
variable {w S R : ℝ}

structure Match (s : Strip w S R) (e : Coord → X) (j : X ≃ Y) where
  t : Coord → Y
  i : X ≃ Y
  inside : EqOn t (i ∘ e ∘ s.jump) (tubeDomain w)
  outside {x : X} (hx : x ∉ e '' tubeDomain w) : (i : X → Y) =ᶠ[𝓝 x] j
  i_la {x} (hx : x ∉ e '' s.cut) : LocalDiffeomorphismAt ⊤ i x
  e_injective : InjOn e (tubeDomain w)
  e_la {z} (hz : z ∈ tubeDomain w) : LocalDiffeomorphismAt ⊤ e z
  t_la {z} (hz : z ∈ tubeDomain w) : LocalDiffeomorphismAt ⊤ t z

variable {s : Strip w S R} {e : Coord → X} {j : X ≃ Y}
variable {z : Coord}

theorem Strip.jump_localDiffeomorphismAt (hz : z ∉ s.cut) : LocalDiffeomorphismAt ⊤ s.jump z :=
  (le_or_gt z.2.1 s.v).elim
    (fun hu => LocalDiffeomorphismAt.id.congr (s.jump_trivial hz hu))
    (MeridianTwist.jump_localDiffeomorphismAt_above _)

theorem matchExists [T2Space X] (s : Strip w S R)
    (good : (replacement w e).SurgeryConditions) (hdone : (replacement w e).IsSurgeryMarking j) :
    Nonempty (Match s e j) := by
  have hla : ∀ z ∈ tubeDomain w, LocalDiffeomorphismAt ⊤ e z := good.tube_localDiffeomorphismAt
  let t := j ∘ e ∘ MeridianTwist.twist w
  have ht : ∀ z ∈ tubeDomain w, LocalDiffeomorphismAt ⊤ t z := hdone.new_localDiffeomorphismAt
  obtain ⟨i, h₁, h₂⟩ := MeridianTwist.match_jump s.hw s.hv good.tube_injective j
  have hins : EqOn (i ∘ e ∘ s.jump) t (tubeDomain w) := fun z => h₁ z
  have hout {x} (hx : x ∉ e '' tubeDomain w) : (i : X → Y) =ᶠ[𝓝 x] j := by
    have hs := closedTubeDomain_subset (half_lt_self s.hw)
    have hc : IsClosed (e '' closedTubeDomain (w/2)) :=
      ((closedTubeDomain_compact _).image_of_continuousOn fun z hz =>
        (hla z (hs hz)).smoothAt.continuousAt.continuousWithinAt).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds (fun h => hx (image_mono hs h))] with y hy
    exact h₂ y hy
  refine ⟨⟨t, i, hins.symm, hout, ?_, good.tube_injective, hla _, ht _⟩⟩
  intro x hx
  by_cases hin : x ∈ e '' tubeDomain w
  · obtain ⟨y, hy, rfl⟩ := hin
    obtain ⟨z, hz, rfl⟩ := (MeridianTwist.jump_bij w s.v).surjOn hy
    have hz' : z ∉ s.cut := fun hz' => hx ⟨s.jump z, hz', rfl⟩
    have hl : LocalDiffeomorphismAt ⊤ (e ∘ s.jump) z := (hla _ hy).comp (s.jump_localDiffeomorphismAt hz')
    have h : LocalDiffeomorphismAt ⊤ (i ∘ e ∘ s.jump) z :=
      (ht z hz).congr (hins.eventuallyEq_of_mem ((tubeDomain_open w).mem_nhds hz))
    exact h.of_comp_right hl
  · exact (hdone.mark_localDiffeomorphismAt x (fun h => hin (image_mono (axis_subset_tubeDomain s.hw) h))).congr
      (hout hin)

namespace Match

variable (m : Match s e j)

theorem onPatch (hp : z ∈ s.patch) : m.t z = m.i (e z) := by
  rw [m.inside (s.patch_tubeDomain hp), Function.comp_apply, Function.comp_apply, s.jump_patch hp]

theorem nearPatch (hp : z ∈ s.patch) (hz : z ∉ s.cut) :
    m.t =ᶠ[𝓝 z] m.i ∘ e := by
  filter_upwards [(tubeDomain_open w).mem_nhds (s.patch_tubeDomain hp),
    s.jump_trivial hz hp.2.2] with y hy he
  rw [m.inside hy, Function.comp_apply, Function.comp_apply, he]
  rfl

theorem cut_image :
    m.i '' (e '' s.cut) = m.t '' s.cut := by
  rw [image_image]
  exact EqOn.image_eq fun z hz => (m.onPatch (s.cut_patch hz)).symm

include m

theorem closed [T2Space X] {K : Set Coord}
    (h : K ⊆ s.patch) (hc : IsCompact K) :
    IsClosed (e '' K) :=
  (hc.image_of_continuousOn fun _ hz =>
    (m.e_la (s.patch_tubeDomain (h hz))).smoothAt.continuousAt.continuousWithinAt).isClosed

theorem patch_closed [T2Space X] : IsClosed (e '' s.patch) :=
  m.closed Subset.rfl s.patch_compact

theorem cut_closed [T2Space X] : IsClosed (e '' s.cut) :=
  m.closed s.cut_patch s.cut_compact

theorem image_closed [T2Space Y] : IsClosed (m.i '' (e '' s.cut)) := by
  rw [m.cut_image]
  exact (s.cut_compact.image_of_continuousOn fun _ hz =>
    (m.t_la (s.patch_tubeDomain (s.cut_patch hz))).smoothAt.continuousAt.continuousWithinAt).isClosed

theorem image_small :
    ∃ f : (ℝ × UnitAddCircle) × UnitAddCircle → Y, ∃ K,
      IsCompact K ∧ (∀ z ∈ K, SmoothAt ⊤ f z) ∧ m.i '' (e '' s.cut) = f '' K := by
  let K : Set ((ℝ × UnitAddCircle) × UnitAddCircle) :=
    (Icc (-(w/8)) (w/8) ×ˢ univ) ×ˢ univ
  let g : (ℝ × UnitAddCircle) × UnitAddCircle → Coord := fun z => (z.1, s.v, z.2)
  have hm : MapsTo g K s.cut := fun _ hz => ⟨abs_le.mpr hz.1.1, rfl⟩
  have hi : g '' K = s.cut := by
    refine hm.image_subset.antisymm fun z hz => ?_
    refine ⟨(z.1, z.2.2), ⟨⟨abs_le.mp hz.1, trivial⟩, trivial⟩, ?_⟩
    exact Prod.ext rfl (Prod.ext hz.2.symm rfl)
  refine ⟨m.t ∘ g, K, (isCompact_Icc.prod isCompact_univ).prod isCompact_univ, ?_, ?_⟩
  · intro z hz
    have h : SmoothAt ⊤ g z := smoothAt_id.fst.prodMk (smoothAt_const.prodMk smoothAt_id.snd)
    exact (m.t_la (s.patch_tubeDomain (s.cut_patch (hm hz)))).smoothAt.comp h
  · rw [m.cut_image, image_comp, hi]

end Match

end

/-! ## Geometry in the new tube -/

section
variable {w S R : ℝ}

/-- Replacement geometry on the strip. -/
structure Fill (s : Strip w S R) (L C η : ℝ) where
  fieldB : Coord → CalibrationClass (TangentFiber Coord)
  reg (D : ℝ) {z : Coord} (hu : 0 < z.2.1) : CalibrationClass.RegularAt (fun _ => fieldB) D z
  axis (z) : (fieldB z).axis = (base L z).axis
  vol (z) : (fieldB z).volume = (base L z).volume
  metric {z} (hz : z ∈ s.patch) (v : TangentFiber Coord) :
    (fieldB z).metric v v ≤ C * (base L z).metric v v
  small {z} (hz : z ∈ s.patch) :
    CalibrationClass.Bound 1 1 (fieldB z) ∧ (fieldB z).torsion.norm ≤ η
  overlap {z} (hz : z ∉ s.patch) : CalibrationClass.pullField s.jump (base L) z = fieldB z

end

noncomputable section
open ProductGeometry DehnTwist

namespace TubeModel

variable {w S R : ℝ} (s : Strip w S R)

def A (L : ℝ) : Coord → SurfaceCalibration V :=
    spin L (MeridianTwist.gain w) (MeridianTwist.phase w) s.b

def B (z : Coord) : SurfaceCalibration V :=
  (cusp z.2.1).pull (ContinuousLinearMap.snd ℝ _ _)

/-- Recipe. -/
def model (L : ℝ) (z : Coord) : SignedCalibration V :=
  (A s L z).pair (B z)

theorem repA (L : ℝ) (z : Coord) : (A s L z).Representable :=
  SurfaceCalibration.rep_ofFrame ..

theorem repB (z : Coord) : (B z).Representable :=
  hyper_rep.pull _

variable {z : Coord} {L C : ℝ}

theorem regular (hL : 0 < L) (hu : 0 < z.2.1) (D : ℝ) :
    CalibrationClass.RegularAt (fun _ x => (model s L x).forgetSign) D z := by
  have ha : SurfaceCalibration.RegularAt (fun _ => A s L) D z :=
    spin_regular (MeridianTwist.smooth_gain _) (MeridianTwist.smooth_phase _) (MeridianTwist.deriv_phase _)
      s.smooth (by positivity) D
  have hb : SurfaceCalibration.RegularAt (fun _ x => cusp x.1) D z.2 :=
    hyper_regular (by positivity) D
  exact (ha.pair hb.snd).forgetSign

theorem symplectic (L : ℝ) (z : Coord) :
    (model s L z).forgetSign.axis = (base L z).axis ∧
    (model s L z).forgetSign.volume = (base L z).volume := by
  rw [base, SignedCalibration.axis_forgetSign, SignedCalibration.axis_forgetSign, SignedCalibration.volume_forgetSign, SignedCalibration.volume_forgetSign,
    SignedCalibration.volume, SignedCalibration.volume, model, SurfaceCalibration.prod, SurfaceCalibration.area_pair, SurfaceCalibration.area_pair,
    A, spin_area, SurfaceCalibration.area_pull]
  exact ⟨rfl, rfl⟩

theorem overlap (L : ℝ) (hz : z ∉ s.patch) :
    CalibrationClass.pullField s.jump (base L) z = (model s L z).forgetSign := by
  rw [CalibrationClass.pullField]
  change (base L z).pull _ = _
  rcases le_or_gt z.2.1 s.v with hu|hu
  · have hj := s.jump_trivial (fun h => hz (s.cut_patch h)) hu
    rw [diff_congr hj, diff_id, CalibrationClass.pull_id,
      model, A, spin_zero (s.off_patch hz hu)]
    rfl
  · let f := rotate (MeridianTwist.gain w) ∘ (Prod.fst : Coord → Cyl)
    have hj : s.jump =ᶠ[𝓝 z] fun x => (f x, x.2) := MeridianTwist.jump_above w hu
    have hg := MeridianTwist.smooth_gain w
    have hf : SmoothAt 1 f z := ((rotate_smooth hg).smoothAt.of_le le_top).comp smoothAt_fst
    obtain ⟨hb, hd⟩ := s.above hu.le
    rw [diff_congr hj, diff_prodMk hf smoothAt_snd, diff_prod2, base,
      ← SignedCalibration.forgetSign_pull, SurfaceCalibration.pull_prod, model, A, spin_one hg hb hd]
    rfl

abbrev HasBound (C L : ℝ) (z : Coord) : Prop :=
  SpinBound C L (MeridianTwist.gain w) (MeridianTwist.phase w) s.b z

theorem metric (hC : 1 ≤ C) (h : HasBound s C L z) (v : V) :
    (model s L z).metric v v ≤ C * (base L z).metric v v := by
  change _ ≤ C * ((hyper L z.1.1).metric v.1 v.1 + (B z).metric v v)
  rw [mul_add]
  exact add_le_add (h.metric v) (le_mul_of_one_le_left ((repB z).nonneg v) hC)

/-! Small torsion -/

theorem pair_test {a b : SurfaceCalibration V} (ha : a.Representable) (hb : b.Representable)
    {c : ℝ}
    (ht : ∀ p ∈ a.phaseClass, UnitBallBound (a.pair b).metric c p.2)
    (hf : b.Flat) :
    ∀ p ∈ (a.pair b).phaseClass, UnitBallBound (a.pair b).metric (3*c) p.2 := by
  have h : ∀ p ∈ b.phaseClass, UnitBallBound (a.pair b).metric 0 p.2 := by
    intro p hp
    rw [hf _ hp]
    exact UnitBallBound.zero
  simpa only [mul_zero, add_zero] using SurfaceCalibration.testBound_pair ha hb ht h

theorem sizes {w : SignedCalibration V} {c : ℝ}
    (hw : w.Representable) (hl : w.logDerivative = 0)
    (ht : ∀ p ∈ w.phaseClass, UnitBallBound w.metric c p.2) :
    w.torsion.norm ≤ 2*c ∧ w.torsion.bare ≤ 2*c ∧ w.torsion.p ≤ 2*c := by
  obtain ⟨e, f, q, l, n, hw⟩ := hw
  have hb : UnitBallBound w.metric c n := by
    apply ht (e ⋏ᵢ f, n)
    rw [hw, SignedCalibration.phaseClass_ofFrame]
    exact phaseOrbit_self ..
  have hn := SignedCalibration.torsion_norm_le hw hb
  refine ⟨hn, SignedCalibration.torsion_bare_le hw ?_, w.torsion_p_le_norm.trans hn⟩
  rw [hw, SignedCalibration.l_ofFrame] at hl
  simpa [hl] using hb

theorem test_bound (hu : 0 < z.2.1) (h : HasBound s C L z)
    {δ : ℝ} (hδ : 0 < δ) (hs : |z.2.1 * deriv s.b z.2.1| ≤ δ) :
    ∀ p ∈ (model s L z).phaseClass, UnitBallBound (model s L z).metric (3*(C*δ)) p.2 := by
  have hd : UnitBallBound (B z).metric δ (db s.b z.2.1) := by
    apply UnitBallBound.pull
    apply ((cusp_dp hu).smul _).mono
    rwa [abs_mul, abs_of_pos hu, mul_comm] at hs
  refine pair_test (repA s L z) (repB z) ?_ (hyper_flat.pull _)
  intro p hp
  exact h.torsion hδ.le
    (fun v => le_add_of_nonneg_right ((repB z).nonneg v))
    (hd.mono_gram fun v => le_add_of_nonneg_left ((repA s L z).nonneg v)) hp

theorem small (hu : 0 < z.2.1) (h : HasBound s C L z)
    {η δ : ℝ} (hδ : 0 < δ) (hs : |z.2.1 * deriv s.b z.2.1| ≤ δ)
    (hη : 2*(3*(C*δ)) ≤ min 0.8 η) :
    CalibrationClass.Bound 1 1 (model s L z).forgetSign ∧ (model s L z).forgetSign.torsion.norm ≤ η := by
  have hr : (model s L z).Representable := (repA s L z).pair (repB z)
  have hl : (model s L z).logDerivative = 0 := by
    simp [model, A, B, spin, cusp, hyper]
  have hq : (model s L z).weight = 1 := mul_one _
  obtain ⟨hn, hb, hp⟩ := sizes hr hl (test_bound s hu h hδ hs)
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hη
  have hm := h₁.trans (show (0.8 : ℝ) ≤ 1 by norm_num)
  rw [SignedCalibration.bound_forgetSign, SignedCalibration.torsion_forgetSign]
  exact ⟨⟨by simp [hq], hb.trans hm, hn.trans hm, hp.trans h₁⟩, hn.trans h₂⟩

end TubeModel

open TubeModel

theorem fill_exists {w S L : ℝ} (hw : 0 < w) (hS : 0 < S) (hL : 0 < L) :
    ∃ C ≥ 1, ∀ η > 0, ∀ᶠ R in atTop, ∃ s : Strip w S R, Nonempty (Fill s L C η) := by
  obtain ⟨C, hC, hh⟩ := spin_bound L (MeridianTwist.smooth_gain w) (MeridianTwist.smooth_phase w)
    (Icc (-w) w) isCompact_Icc
  refine ⟨C, hC, fun η hη => ?_⟩
  have hC' := zero_lt_one.trans_le hC
  let δ := min 0.8 η / (6*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : 2*(3*(C*δ)) ≤ min 0.8 η := by
    rw [show 2*(3*(C*δ)) = 6*C*δ by ring, mul_div_cancel₀ _ (by positivity)]
  filter_upwards [Strip.exists_slow hw hS hδ] with R hR
  obtain ⟨s, hs⟩ := hR
  have H {z} (hz : z ∈ s.patch) : HasBound s C L z :=
    hh _ _ (abs_le.mp (s.patch_tubeDomain hz).1.le) (by positivity) (s.range _)
  exact ⟨s, ⟨{
    fieldB := fun z => (model s L z).forgetSign
    reg := fun D _ hu => regular s hL hu D
    axis := fun z => (symplectic s L z).1
    vol := fun z => (symplectic s L z).2
    metric := fun hz => metric s hC (H hz)
    small := fun hz => small s (s.patch_pos hz) (H hz) hδ (hs _) hδ'
    overlap := overlap s L
  }⟩⟩

end

/-! ## Gluing -/

section

section Tools

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : E →L[ℝ] F}

theorem alt_injective (h : L.IsInvertible) {n : ℕ} :
    Function.Injective (Alternating.pull L : Alternating F ℝ n → _) := by
  intro a b he
  ext v : 1
  choose w hw using fun i => h.surjective (v i)
  rw [show v = _ from (funext hw).symm]
  exact DFunLike.congr_fun he w

theorem axis_cancel {u v : CalibrationClass F} (h : L.IsInvertible)
    (he : (u.pull L).axis = (v.pull L).axis) :
    u.axis = v.axis := by
  rw [CalibrationClass.axis_pull, CalibrationClass.axis_pull] at he
  exact (image_injective.mpr (alt_injective h)) he

variable {U V : Type}
  [TopologicalSpace U] [Space U] [Model U E] [RegularModel U ⊤]
  [TopologicalSpace V] [Space V] [Model V F] [RegularModel V ⊤]
  {f : U → V} {x : U}

theorem iso (h : LocalDiffeomorphismAt ⊤ f x) : (diff f x).IsInvertible :=
  ⟨(h.of_le le_top).diffEquiv, rfl⟩

theorem volume_ne_iff {B : V → CalibrationClass F} (h : LocalDiffeomorphismAt ⊤ f x) :
    (CalibrationClass.pullField f B x).volume ≠ 0 ↔ (B (f x)).volume ≠ 0 := by
  rw [CalibrationClass.pullField, CalibrationClass.volume_pull, Ne, ← Alternating.pull_zero (diff f x),
    (alt_injective (iso h)).eq_iff]

theorem calibrationClass_nonneg {b : CalibrationClass E} (h : b.Representable) (x : E) :
    0 ≤ b.metric x x := by
  obtain ⟨_, ⟨e, f, q, l, n, rfl⟩, rfl⟩ := h
  exact add_nonneg (complexGram_nonneg e x) (complexGram_nonneg f x)

end Tools

venue X (Rn 4)
venue Y (Rn 4)

variable {w S R L C η : ℝ} {s : Strip w S R}
variable {e : Coord → X} {j : X ≃ Y}
variable {A : ℝ → X → CalibrationClass (TangentFiber X)} {B : ℝ → Y → CalibrationClass (TangentFiber Y)}
variable {x : X} {z : Coord}
variable {m : Match s e j} {f : Fill s L C η}

omit [TopologicalSpace X] [Space X] [Model X (Rn 4)] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem offWall (hx : x ∉ e '' s.patch) : x ∉ e '' s.cut :=
  fun h => hx (image_mono s.cut_patch h)

theorem patch_zone (hz : z ∈ s.patch) : z ∈ zone w S R :=
  (s.patch_nhds hz).self_of_nhds

/-! First glue pointwise data. -/

structure Glued (m : Match s e j) (f : Fill s L C η)
    (A : ℝ → X → CalibrationClass (TangentFiber X)) (B : ℝ → Y → CalibrationClass (TangentFiber Y)) : Prop where
  old (D : ℝ) {x} (hx : x ∉ e '' s.patch) : CalibrationClass.pullField m.i (B D) x = A D x
  new (D : ℝ) {z} (hz : z ∈ s.patch) : CalibrationClass.pullField m.t (B D) z = f.fieldB z

omit [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem glue (m : Match s e j) (f : Fill s L C η)
    (A : ℝ → X → CalibrationClass (TangentFiber X)) : ∃ B, Glued m f A B := by
  have h (D : ℝ) (y : Y) : ∃ b : CalibrationClass (TangentFiber Y),
      (∀ x ∉ e '' s.patch, m.i x = y → b.pull (diff m.i x) = A D x) ∧
      (∀ z ∈ s.patch, m.t z = y → b.pull (diff m.t z) = f.fieldB z) := by
    obtain ⟨x, rfl⟩ := m.i.surjective y
    by_cases hx : x ∈ e '' s.patch
    · obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨b, hb⟩ := (CalibrationClass.pull_bijective
        (iso (m.t_la (s.patch_tubeDomain hz)))).surjective (f.fieldB z)
      refine ⟨b, ?_, ?_⟩
      · exact fun _ hn hi => (hn ⟨z, hz, m.i.injective hi.symm⟩).elim
      · intro z' hz' he
        rw [m.onPatch hz'] at he
        rw [m.e_injective (s.patch_tubeDomain hz') (s.patch_tubeDomain hz) (m.i.injective he)]
        exact hb
    · obtain ⟨b, hb⟩ := (CalibrationClass.pull_bijective
        (iso (m.i_la (offWall hx)))).surjective (A D x)
      refine ⟨b, ?_, ?_⟩
      · intro x' _ he
        rw [m.i.injective he]
        exact hb
      · intro z hz he
        rw [m.onPatch hz] at he
        exact (hx ⟨z, hz, m.i.injective he⟩).elim
  choose B hB using h
  exact ⟨B, fun D _ hx => (hB D _).1 _ hx rfl, fun D _ hz => (hB D _).2 _ hz rfl⟩

namespace Glued

variable (h : Glued m f A B) (hA : Band w S R L e A)
include h hA

/-! The patch agreement extends to the larger band. -/

omit [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem band (D : ℝ) (hz : z ∈ zone w S R) :
    CalibrationClass.pullField m.t (B D) z = f.fieldB z := by
  by_cases hp : z ∈ s.patch
  · exact h.new D hp
  have hz' : s.jump z ∈ zone w S R := hz
  have hx : e (s.jump z) ∉ e '' s.patch := by
    rintro ⟨y, hy, he⟩
    rw [m.e_injective (s.patch_tubeDomain hy) hz'.1 he] at hy
    exact hp hy
  have hi : LocalDiffeomorphismAt ⊤ m.i ((e ∘ s.jump) z) := m.i_la (offWall hx)
  have he := m.e_la hz'.1
  have hj := s.jump_localDiffeomorphismAt (fun h => hp (s.cut_patch h))
  rw [CalibrationClass.pullField_congr (m.inside.eventuallyEq_of_mem ((tubeDomain_open w).mem_nhds hz.1)),
    CalibrationClass.pullField_comp hi.smoothAt (he.smoothAt.comp hj.smoothAt), CalibrationClass.pullField_comp he.smoothAt hj.smoothAt, ← f.overlap hp]
  have hbase := hA.model D hz'
  exact congrArg (CalibrationClass.pull (diff s.jump z))
    ((congrArg (CalibrationClass.pull (diff e (s.jump z))) (h.old D hx)).trans hbase)

omit [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace
    X] [BorelSpace X] [Unparameterized X] in
theorem regular (D : ℝ) (y : Y) : CalibrationClass.RegularAt B D y := by
  obtain ⟨x, rfl⟩ := m.i.surjective y
  by_cases hx : x ∈ e '' s.patch
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [← m.onPatch hz, ← CalibrationClass.regular_pullFamily_iff (m.t_la (s.patch_tubeDomain hz))]
    apply CalibrationClass.RegularAt.congr (f.reg D (s.patch_pos hz))
    filter_upwards [continuous_snd.continuousAt.eventually (s.patch_nhds hz)] with p hp
    exact h.band hA _ hp
  · rw [← CalibrationClass.regular_pullFamily_iff (m.i_la (offWall hx))]
    apply CalibrationClass.RegularAt.congr (hA.reg D x)
    filter_upwards [continuous_snd.continuousAt.eventually
      (m.patch_closed.isOpen_compl.eventually_mem hx)] with p hp
    exact h.old _ hp

omit [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem volume (D : ℝ) (y : Y) : (B D y).volume ≠ 0 := by
  obtain ⟨x, rfl⟩ := m.i.surjective y
  by_cases hx : x ∈ e '' s.patch
  · obtain ⟨z, hz, rfl⟩ := hx
    have ht := m.t_la (s.patch_tubeDomain hz)
    have he := m.e_la (s.patch_tubeDomain hz)
    rw [← m.onPatch hz, ← volume_ne_iff ht, h.new D hz, f.vol, ← hA.model D (patch_zone hz),
      volume_ne_iff he]
    exact hA.vol _ _
  · rw [← volume_ne_iff (m.i_la (offWall hx)), h.old D hx]
    exact hA.vol _ _

/-! Patch estimates. -/

omit hA [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
theorem small (hz : z ∈ s.patch) (D : ℝ) :
    CalibrationClass.Bound 1 1 (B D (m.t z)) ∧ (B D (m.t z)).torsion.norm ≤ η := by
  have ht := iso (m.t_la (s.patch_tubeDomain hz))
  have hs := f.small hz
  rwa [← h.new D hz, CalibrationClass.pullField, CalibrationClass.bound_pull ht, CalibrationClass.torsion_pull ht] at hs

omit hA [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
theorem patch_const (hz : z ∈ s.patch) (D D' : ℝ) :
    B D (m.t z) = B D' (m.t z) :=
  (CalibrationClass.pull_bijective (iso (m.t_la (s.patch_tubeDomain hz)))).injective
    ((h.new D hz).trans (h.new D' hz).symm)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
theorem comparison (hC : 1 ≤ C)
    (D : ℝ) (hx : x ∉ e '' s.cut) :
    (CalibrationClass.pullField m.i (B D) x).axis = (A D x).axis ∧
    ∀ v, (CalibrationClass.pullField m.i (B D) x).metric v v ≤ C * (A D x).metric v v := by
  by_cases hp : x ∈ e '' s.patch
  · obtain ⟨z, hz, rfl⟩ := hp
    have he := m.e_la (s.patch_tubeDomain hz)
    have heq : m.t =ᶠ[𝓝 z] m.i ∘ e :=
      m.nearPatch hz (fun hz' => hx ⟨z, hz', rfl⟩)
    have h₁ : (CalibrationClass.pullField m.i (B D) (e z)).pull (diff e z) = f.fieldB z := by
      change CalibrationClass.pullField _ (CalibrationClass.pullField _ _) _ = _
      rw [← CalibrationClass.pullField_comp (m.i_la hx).smoothAt he.smoothAt, ← CalibrationClass.pullField_congr heq, h.new D hz]
    have h₂ : (A D (e z)).pull (diff e z) = base L z := hA.model D (patch_zone hz)
    constructor
    · apply axis_cancel (iso he)
      rw [h₁, h₂]
      exact f.axis z
    · intro v
      obtain ⟨u, rfl⟩ := (iso he).surjective v
      have h' := f.metric hz u
      rw [← h₁, ← h₂, CalibrationClass.g_pull, CalibrationClass.g_pull] at h'
      exact h'
  · rw [h.old D hp]
    exact ⟨rfl, fun v =>
      le_mul_of_one_le_left (calibrationClass_nonneg (hA.reg D x).rep v) hC⟩

end Glued

omit [MeasurableSpace Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized
    Y] [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X]
    [Unparameterized X] in
theorem glue_transfer (hA : Band w S R L e A)
    (m : Match s e j) (f : Fill s L C η) (hC : 1 ≤ C) :
    ∃ B i W, Transfer w S R C η e j A B i W := by
  obtain ⟨B, h⟩ := glue m f A
  refine ⟨B, m.i, e '' s.cut, {
    reg := h.regular hA
    vol := h.volume hA
    wall := by rw [← s.wall]; rfl
    closed := m.cut_closed
    image_closed := m.image_closed
    image_small := m.image_small
    outside := m.outside
    la := m.i_la
    axis := fun hx D => (h.comparison hA hC D hx).1
    metric := fun hx D => (h.comparison hA hC D hx).2
    patch := ?_
  }⟩
  intro x
  by_cases hx : x ∈ e '' s.patch
  · obtain ⟨z, hz, rfl⟩ := hx
    right
    rw [← m.onPatch hz]
    exact ⟨⟨z, patch_zone hz, rfl⟩, h.patch_const hz, h.small hz⟩
  · left
    exact ⟨offWall hx, fun D => h.old D hx⟩

end

/-! ## Result -/

venue X (Rn 4)
venue Y (Rn 4)

omit [MeasurableSpace Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized
    Y] [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X]
    [Unparameterized X] in
public theorem exists_transfer [Boundaryless X] [Boundaryless Y]
    {w S L : ℝ} {e : Coord → X} {j : X ≃ Y}
    (hw : 0 < w) (hS : 0 < S) (hL : 0 < L)
    (good : (replacement w e).SurgeryConditions)
    (done_ : (replacement w e).IsSurgeryMarking j) :
    ∃ C ≥ 1, ∀ η > 0, ∀ᶠ R : ℝ in atTop, ∀ A,
      Band w S R L e A →
      ∃ B i W, Transfer w S R C η e j A B i W := by
  obtain ⟨C, hC, hf⟩ := fill_exists hw hS hL
  refine ⟨C, hC, fun η hη => ?_⟩
  filter_upwards [hf η hη] with R h
  obtain ⟨s, ⟨f⟩⟩ := h
  obtain ⟨m⟩ := matchExists s good done_
  exact fun _ hA => glue_transfer hA m f hC

end Yamabe.Surgery.ArcTorus.Twist

end OAI

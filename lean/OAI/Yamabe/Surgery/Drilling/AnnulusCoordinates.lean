module

public import OAI.Yamabe.Surgery.Drilling.GlueCoordinateChartIdentities
public import OAI.Yamabe.Surgery.Drilling.AnnulusGeometry
public import OAI.Yamabe.Monopole.AlmostKahlerValid
public import OAI.Yamabe.Manifolds.AtlasLocalDifferential
public import OAI.Yamabe.Manifolds.ProductModel
public import OAI.Yamabe.Fredholm.OrientationMaps
public import OAI.Yamabe.Surgery.Drilling.AnnulusScales
public import OAI.Yamabe.Surgery.Drilling.AnnulusEstimates
public import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
public import OAI.Yamabe.Localization.CoreFlipDef
public import OAI.Yamabe.Manifolds.Solder.Orientation
public import OAI.Yamabe.Monopole.SpinOriented
public import OAI.Yamabe.Manifolds.Riemannian.Regularity
public import OAI.Yamabe.Surgery.Drilling.TaperOrientation

namespace OAI

/-! # The local half lift
Generic interface for both the flat identification on the cap and the
outer holonomy corridor formulas.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Surgery.Drilling.HolonomyTransfer

open Filter Topology
open Manifolds Monopole _root_.OAI.Yamabe.Localization
open scoped Yamabe.NormedInstances

variable {Y F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace Y] [Space Y] [Model Y F] [RegularModel Y ⊤]

/-- A choice of half in cap coordinates over an incoming parametrization. -/
structure Lift (f v : Y → AmbientCapPoint) (y : Y) : Prop where
  la : LocalDiffeomorphismAt ⊤ v y
  lifts : doubleAngle ∘ v =ᶠ[𝓝 y] f

/-- Corresponding raw-coordinate lift. -/
def back (R : ℝ) (v : Y → AmbientCapPoint) : Y → AmbientCapPoint :=
  halfBack (k R) ∘ v

variable {f v : Y → AmbientCapPoint} {y : Y} {R : ℝ}

lemma exists_lift (hf : LocalDiffeomorphismAt ⊤ f y) : ∃ v, Lift f v y := by
  obtain ⟨w, hw⟩ := surjective_doubleAngle (f y)
  obtain ⟨g, hg⟩ := localDiffeomorphismAt_doubleAngle w
  have hg' := hg.symm.localDiffeomorphismAt
  have eq := hg.right
  rw [hw] at hg' eq
  exact ⟨g ∘ f, hg'.comp hf, hf.continuousAt.eventually eq⟩

lemma Lift.eventually (h : Lift f v y) : ∀ᶠ z in 𝓝 y, Lift f v z := by
  filter_upwards [h.la.eventually, eventually_eventually_nhds.mpr h.lifts]
    with z hz hz' using ⟨hz, hz'⟩

lemma Lift.eq (h : Lift f v y) : doubleAngle (v y) = f y :=
  h.lifts.eq_of_nhds

lemma Lift.zeta (h : Lift f v y) : (v y).1 = (f y).1 :=
  by rw [← h.eq]; rfl

lemma Lift.norm_back (h : Lift f v y) (R : ℝ) : ‖(back R v y).1‖ = k R * ‖(f y).1‖ := by
  rw [back, Function.comp_apply, norm_halfBack, h.zeta, abs_of_pos (k_pos R)]

lemma Lift.back_localDiffeomorphismAt (h : Lift f v y) (R : ℝ) : LocalDiffeomorphismAt ⊤
    (back R v) y :=
  (localDiffeomorphismAt_halfBack (k_pos R) _).comp h.la

include F in
omit [FiniteDimensional ℝ F] in
lemma Lift.diff_lift (h : Lift f v y) (u : F) :
    diff v y u = ((diff f y u).1, (diff f y u).2.1 / 2, (diff f y u).2.2) := by
  rw [← diff_congr h.lifts, diff_comp ((localDiffeomorphismAt_doubleAngle _).smoothAt.of_le le_top) (h.la.smoothAt.of_le le_top),
    ContinuousLinearMap.comp_apply, diff_doubleAngle]
  simp

open scoped Real

omit [FiniteDimensional ℝ F] in
lemma Lift.diff_back (h : Lift f v y) (R : ℝ) (u : F) :
    diff (back R v) y u =
      ((k R : ℂ) * (AddCircle.toCircle (v y).2.1 : ℂ) *
          ((diff v y u).1 + ((2 * π : ℝ) : ℂ) * Complex.I * (f y).1 * ((diff v y u).2.1 : ℂ)),
       mixC (diff v y u).2.1 (diff v y u).2.2,
       mixF (diff v y u).2.1 (diff v y u).2.2) := by
  rw [back, diff_comp ((localDiffeomorphismAt_halfBack (k_pos R) _).smoothAt.of_le le_top) (h.la.smoothAt.of_le le_top),
    ContinuousLinearMap.comp_apply, diff_halfBack, h.zeta, mixC, mixF, neg_mul]

section Pull

/-! Pullback identities allowing local equality of compositions. -/

variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [Space X] [Model X E] [RegularModel X ⊤]
variable {Z G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace Z] [Space Z] [Model Z G] [RegularModel Z ⊤]

variable {u : Y → Z} {g : Z → X} {m : Y → X}

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
lemma inv_diff (h : LocalDiffeomorphismAt ⊤ u y) : (diff u y).IsInvertible :=
  ⟨(h.of_le le_top).diffEquiv, rfl⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] in
lemma orien_comp (o : Orientation X) (hg : LocalDiffeomorphismAt ⊤ g (u y))
    (hu : LocalDiffeomorphismAt ⊤ u y)
    (hm : m =ᶠ[𝓝 y] g ∘ u) :
    o.pull m y = (o.pull g).pull u y := by
  change (Fredholm.LinearOrientation.cmap (diff m y)).symm (o (m y)) = _
  rw [hm.eq_of_nhds, diff_congr hm, diff_comp (hg.smoothAt.of_le le_top) (hu.smoothAt.of_le le_top)]
  change (Fredholm.LinearOrientation.fmap (((diff g (u y)).toLinearMap).comp (diff u y).toLinearMap)).symm _ = _
  rw [Fredholm.LinearOrientation.fmap_comp]
  · rw [Fredholm.SignEquiv.symm_apply_eq, Fredholm.SignEquiv.trans_apply]
    simp only [Orientation.pull, Orientation.pullWithin, Fredholm.LinearOrientation.cmap, diff, Fredholm.SignEquiv.apply_symm_apply,
      Function.comp_apply]
  · exact (inv_diff hg).bijective
  · exact (inv_diff hu).bijective

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] in
lemma metric_comp (a : Riemannian X) (hg : LocalDiffeomorphismAt ⊤ g (u y))
    (hu : LocalDiffeomorphismAt ⊤ u y)
    (hm : m =ᶠ[𝓝 y] g ∘ u) :
    a.pull m y = (a.pull g).pull u y := by
  change (a (m y)).pull (diff m y) = _
  rw [hm.eq_of_nhds, diff_congr hm, diff_comp (hg.smoothAt.of_le le_top) (hu.smoothAt.of_le le_top)]
  ext
  rfl

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
lemma ak_comp (a : X → TwistedAlmostKahler E) (hg : LocalDiffeomorphismAt ⊤ g (u y))
    (hu : LocalDiffeomorphismAt ⊤ u y)
    (hm : m =ᶠ[𝓝 y] g ∘ u) :
    TwistedAlmostKahler.mpull m a y = TwistedAlmostKahler.mpull u (TwistedAlmostKahler.mpull g a) y := by
  rw [← TwistedAlmostKahler.mpull_comp (hg.smoothAt.of_le le_top) (hu.smoothAt.of_le le_top)]
  rw [TwistedAlmostKahler.mpull, hm.eq_of_nhds, diff_congr hm]
  rfl

omit [FiniteDimensional ℝ G] in
lemma presents_comp {o : Orientation X} {a : Riemannian X} {b : X → TwistedAlmostKahler E}
    {e : Solder Z E4} {α : Form Z ℝ 1}
    (h : TwistedAlmostKahler.Presents (o.pull g) (a.pull g) (TwistedAlmostKahler.mpull g b) e α (u y))
    (hg : LocalDiffeomorphismAt ⊤ g (u y)) (hu : LocalDiffeomorphismAt ⊤ u y)
    (hm : m =ᶠ[𝓝 y] g ∘ u) :
    TwistedAlmostKahler.Presents (o.pull m) (a.pull m) (TwistedAlmostKahler.mpull m b) (e.pull u) (pullForm u α) y := by
  apply (h.pull hu.smoothAt (inv_diff hu)).congr
  all_goals
    filter_upwards [hu.continuousAt.eventually hg.eventually, hu.eventually,
      eventually_eventually_nhds.mpr hm] with z hz hu' he
  · exact orien_comp _ hz hu' he
  · exact metric_comp _ hz hu' he
  · exact ak_comp _ hz hu' he

end Pull

venues X E
variable {P : CornerProfile} {δ : ℝ} {raw : AmbientCapPoint → X} {o : Orientation X} {b : HybridGeometry X}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma Lift.cap_eq (h : Lift f v y) (ht : DoubleCornerChart δ raw)
    (hs : ‖(back R v y).1‖ < δ) :
    capped (k R) raw (f y) = raw (back R v y) := by
  rw [← h.eq]
  exact ht.capped_doubleAngle _ _ hs

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
/-- Twisted almost Kähler presentation in incoming coordinates by lifting. -/
lemma Lift.presents (h : Lift f v y) (hb : P.LocalModel δ R raw o b) (ht : DoubleCornerChart δ raw)
    (hs : k R * ‖(f y).1‖ < δ) :
    TwistedAlmostKahler.Presents (o.pull (capped (k R) raw ∘ f)) (b.g.pull (capped (k R) raw ∘ f))
      (TwistedAlmostKahler.mpull (capped (k R) raw ∘ f) b.kahlerData)
      ((P.wedge R).pull (back R v)) (pullForm (back R v) CornerProfile.alpha) y := by
  rw [← h.norm_back] at hs
  refine presents_comp (hb.presents _ hs) (ht.la _ hs) (h.back_localDiffeomorphismAt R) ?_
  filter_upwards [h.eventually, (h.back_localDiffeomorphismAt R).continuousAt.fst.norm.eventually (gt_mem_nhds hs)]
    with z hz hz' using hz.cap_eq ht hz'

end Yamabe.Surgery.Drilling.HolonomyTransfer

end
end OAI

namespace OAI

/-! # Rotation to a single-valued coframe
We use `swivel` both on the cap and in cylindrical coordinates.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Surgery.Drilling.HolonomyTransfer

open Filter Topology
open Manifolds Monopole _root_.OAI.Yamabe.Localization
open scoped Yamabe.NormedInstances

open TorusCap

/-- Phase, angles in turns. -/
def wave (a : UnitAddCircle) : ℂ := AddCircle.toCircle a

lemma norm_wave (a : UnitAddCircle) : ‖wave a‖ = 1 := by simp [wave]

/-- Convert the raw output coordinates to cap convention,
including an angle to account for the choice of half lift. -/
def swivel (a : UnitAddCircle) : SO4 :=
  rot01SO a * Holonomy.coreFlipSO

lemma swivel_apply (a : UnitAddCircle) (s t u v : ℝ) :
    SO4.mat (swivel a) (E4.mk s t u v) = concat (wave a * Complex.mk (-s) u) (t, v) := by
  rw [swivel, map_mul, coordinate_identities.mat_rot01SO, Holonomy.coreFlipSO_mat, mul_apply_eq_comp,
    Holonomy.coreFlip_apply, rot01_apply]
  simp [rotCos, rotSin, concat, wave, add_comm]

section

variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [Space X] [Model X E] [RegularModel X ⊤]

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
lemma rotate_on (τ : Solder X E4) (p : X → SO4) (x : X) (v : E) :
    τ.rotate p x v = SO4.mat (p x) (τ x v) := by
  rfl

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
lemma metric_eq {τ e : Solder X E4} {x : X} (h : τ x = e x) :
    τ.metric x = e.metric x := by rw [Solder.metric, Solder.metric, h]

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
lemma orient_eq {τ e : Solder X E4} {x : X} (h : τ x = e x) :
    τ.orient x = e.orient x := by simp only [Solder.orient, Orientation.ofCLM, h]

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
/-- Read metric and orientation through change of coframe. -/
lemma rotate_match {τ e : Solder X E4} {x : X}
    {o : Orientation X} {g : Riemannian X} {a : X → TwistedAlmostKahler E} {α : Form X ℝ 1}
    (h : TwistedAlmostKahler.Presents o g a e α x) {p : X → SO4} (eq : τ x = e.rotate p x) :
    g x = τ.metric x ∧ o x = τ.orient x := by
  rw [metric_eq eq, orient_eq eq, Solder.metric_rotate, Solder.orient_rotate]
  exact ⟨h.metric, h.orient⟩

end

open scoped Real ComplexConjugate

lemma flat_frame (R r u v : ℝ) :
    (Taper.flatProfile R r).frame (u,v) =
      (k R * mixC u v, k R * mixF u v) := by
  simp [Taper.flatProfile, Taper.flatMatrix_apply, k, mixC, mixF]

lemma flat_apply (R : ℝ) (w : AmbientCapPoint) (v : DiskBundle.Vec) :
    Taper.flat R w v =
      concat (-conj v.1 + (π : ℂ) * Complex.I * conj w.1 * v.2.1)
        (k R * mixC (v.2.1/2) v.2.2, k R * mixF (v.2.1/2) v.2.2) := by
  rw [Taper.flat, coordinate_identities.solder_euclidean _ _ rfl rfl]
  rw [flat_frame]
  rfl

lemma flat_orient {R : ℝ} (hR : 1 ≤ R) (w : AmbientCapPoint) :
    Solder.orient (Taper.flat R) w = DiskBundle.orientation := by
  have eq : Taper.solder R 0 = Taper.flat R :=
    funext fun _ => Taper.solder_start hR (.inl le_rfl)
  rw [← eq, Taper.solder_orientation]

/-- Rotate from the lifted raw coframe to the flat corner coframe. -/
lemma Lift.flat {w : AmbientCapPoint} {v : AmbientCapPoint → AmbientCapPoint} (h : Lift id v w)
    (hw : ‖w.1‖ < 10)
    (P : CornerProfile) (R : ℝ) :
    Taper.flat R w =
      ((P.wedge R).pull (back R v)).rotate (fun y => swivel (v y).2.1) w := by
  have hn : ‖(back R v w).1‖ ≤ 0.4 * Real.exp (-R) := by
    rw [h.norm_back, id_eq]
    refine (mul_lt_mul_of_pos_left hw (k_pos R)).le.trans ?_
    unfold k
    linarith [Real.exp_pos (-R)]
  have hc : P.scaledLength R (back R v w).1.re = k R :=
    P.scaledLength_core _ _ ((Complex.abs_re_le_norm _).trans hn)
  have hf : P.scaledLength R (back R v w).1.im = k R :=
    P.scaledLength_core _ _ ((Complex.abs_im_le_norm _).trans hn)
  apply ContinuousLinearMap.ext
  intro u
  have hd := h.diff_back R u
  rw [h.diff_lift, diff_id, id_eq] at hd
  rw [flat_apply, rotate_on]
  change _ = SO4.mat (swivel _) (P.wedge R _ (diff _ _ u))
  rw [P.wedge_apply, swivel_apply, hc, hf, hd]
  let A := (v w).2.1
  let dp := (k R : ℂ) * wave A *
    (u.1 + ((2 * π : ℝ) : ℂ) * Complex.I * w.1 * ((u.2.1/2 : ℝ) : ℂ))

  refine congrArg (concat · _) ?_
  change _ = wave A * Complex.mk (-(dp.re / k R)) (dp.im / k R)
  have eq := flat_normal R (wave A) w.1 u.1 dp (u.2.1/2) (norm_wave A) rfl
  rw [eq, mul_comm Complex.I, show 2 * (u.2.1/2) = u.2.1 by ring]

end Yamabe.Surgery.Drilling.HolonomyTransfer

end

end OAI

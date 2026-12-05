module
public import OAI.Yamabe.Surgery.Drilling.CapChart
public import OAI.Yamabe.Surgery.Drilling.AnnulusGeometry
public import OAI.Yamabe.Surgery.Drilling.Reference
public import OAI.Yamabe.Surgery.Drilling.TaperData
public import OAI.Yamabe.Localization.InitialCore
public import OAI.Yamabe.Localization.PhysicalCore
public import OAI.Yamabe.TorusCap.DiskBundle.Orientation
import OAI.Yamabe.Surgery.Drilling.CoreModel
import OAI.Yamabe.Monopole.AlmostKahlerValid
import OAI.Yamabe.Manifolds.Gram.Basic
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Surgery.Drilling.TaperFrame
import OAI.Yamabe.Localization.CoreChart
import OAI.Yamabe.Surgery.Drilling.TaperProfileIdentities
import OAI.Yamabe.Surgery.Drilling.GlueCoordinateChartIdentities

namespace OAI

/-!
Physical pockets theorem. For each taper status choose an identification
from a short basis on the flat core. This identification is exact not just
for the metric, but also (in the region where it matters) for calibrated
data. As the core and taper freeze, one identification does both jobs:
giving pockets and controlling explicit coframes for the birth calculation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Surgery.Drilling.CoreGeometry
open Yamabe.Manifolds Yamabe.TorusCap Yamabe.Localization Yamabe.Localization.Holonomy Yamabe.Monopole
open Filter Topology Set
open scoped Yamabe.NormedInstances

noncomputable section

namespace LocalModel
venue X E4

/-- Data read off in one pocket, at one point. -/
private structure LocalGeometry (P : CornerProfile) (act : ℝ) (o : Orientation X)
    (b : HybridGeometry X)
    (j : DiskBundle → X) (θ : Solder DiskBundle E4) (M : TangentialFrame) (w : E4) : Prop where
  sa : SmoothAt ⊤ (j ∘ coreMap M) w
  pos : (Fredholm.LinearOrientation.coordinateOrientation 4).Pos (o (j (coreMap M w))) (diff (j ∘ coreMap M) w)
  metric : b.g.pull (j ∘ coreMap M) w = Gram.std E4
  sigma : b.σ (j (coreMap M w)) = 1 - act
  ak : act ≠ 1 → TwistedAlmostKahler.mpull (j ∘ coreMap M) b.kahlerData w = modelAK P w
  coframe : ∀ v, θ.pull (coreMap M) w v =
    rot01 ((M.symm (channels w).2).1 : UnitAddCircle) (coreFlip v)

variable {P : CornerProfile} {R act : ℝ} {o : Orientation X} {j : DiskBundle → X} {θ : Solder DiskBundle E4}
variable {b b₂ : HybridGeometry X} {M : TangentialFrame} {w : E4}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem LocalGeometry.matches (s : LocalGeometry P act o b j θ M w) :
    (model P (1-act)).MatchesAt b (j ∘ coreMap M) w :=
  ⟨s.metric.symm, s.sigma.symm, fun hi => (s.ak (sub_pos.mp hi).ne).symm⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem birth {c : ℝ} (hc : 0 < c) (ha : act ≠ 1)
    (snap : ∀ w ∈ tube c, LocalGeometry P act o b j θ M w) :
    Yamabe.Localization.InitialSolution.InitialCore o b j θ := by
  refine ⟨M,potential,?_⟩
  intro w h
  have hw : w ∈ tube c := by
    show ‖(channels w).1‖ < c
    rwa [h, norm_zero]
  have nh : ∀ᶠ x in 𝓝 w, LocalGeometry P act o b j θ M x :=
    ((isOpen_lt channels.continuous.fst.norm continuous_const).eventually_mem hw).mono snap
  refine ⟨(snap _ hw).sa, (snap _ hw).pos.isInvertible, ?_, ?_, nh.mono (fun x sx => sx.coframe)⟩
  · refine (modelPresents P w).congr
      ?_ (nh.mono (fun _ s => s.metric))
      (nh.mono (fun _ s => s.ak ha))
    filter_upwards [nh] with x sx
    exact (Fredholm.SignEquiv.symm_apply_eq _).mpr sx.pos.cmap_eq.symm
  · ext v
    have h₀ : w 0 = 0 := congrArg Complex.re h
    have h₂ : w 2 = 0 := congrArg Complex.im h
    rw [potential_apply, h₀, h₂, zero_mul, zero_mul, add_zero]
    rfl

variable {δ c tap : ℝ} {raw : AmbientCapPoint → X}

omit [Model X E4] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace
    X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
/-- The two coordinate changes cancel up to scaling. -/
private theorem cancel (t : DoubleCornerChart δ raw) (hk : coreRadius R ≤ δ)
    (hM : M.toContinuousLinearMap = Taper.flatMatrix R) (hw : w ∈ tube 1) :
    capped (coreRadius R) raw (DiskBundle.val (coreMap M w)) = raw (lift R w) := by
  let d := M.symm (channels w).2
  let u := (channels w).1
  let z := (AddCircle.toCircle (-d.1 : UnitAddCircle) : ℂ) * u
  let v : AmbientCapPoint := (z,d.1,d.2)
  have hd : DiskBundle.val (coreMap M w) = doubleAngle v := by
    rw [coreMap_val M hw]
    refine Prod.ext rfl ?_
    refine Prod.ext ?_ rfl
    change (((2 * d.1 : ℝ) : UnitAddCircle)) = (2:ℕ) • (d.1:UnitAddCircle)
    rw [two_mul, two_smul, AddCircle.coe_add]
  have hm : Taper.flatMatrix R d = (w 1,w 3) := by
    rw [← hM]
    exact M.apply_symm_apply _
  rw [Taper.flatMatrix_apply] at hm
  have h1 : w 1 / coreRadius R = 8 * d.1 + 3 * d.2 := (div_eq_iff (kp R).ne').mpr (by
    exact (congrArg Prod.fst hm).symm.trans (mul_comm (coreRadius R) (8 * d.1 + 3 * d.2)))
  have h2 : w 3 / coreRadius R = -(3 * d.1) - d.2 := (div_eq_iff (kp R).ne').mpr (by
    exact (congrArg Prod.snd hm).symm.trans (mul_comm (coreRadius R) (-(3 * d.1) - d.2)))
  have mulcoe (n : ℕ) (x : ℝ) :
      n • (x : UnitAddCircle) = ((n * x : ℝ) : UnitAddCircle) := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
  have back : halfBack (coreRadius R) v = lift R w := by
    unfold halfBack lift
    dsimp only [v]
    rw [h1,h2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only [z,u]
      rw [Complex.real_smul, AddCircle.toCircle_neg, Circle.coe_inv, mul_assoc,
          mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
    · dsimp only
      rw [mulcoe, mulcoe, ← AddCircle.coe_add]
      norm_num
    · dsimp only
      rw [mulcoe, ← AddCircle.coe_neg, ← AddCircle.coe_sub]
      norm_num
  rw [hd, t.capped_doubleAngle, back]
  rw [back]; exact lift_mem hk hw

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem cal
    (t : DoubleCornerChart δ raw) (ref : P.LocalModel δ R raw o b) (hk : coreRadius R ≤ δ)
    (hM : M.toContinuousLinearMap = Taper.flatMatrix R) (hw : w ∈ tube 1) :
    TwistedAlmostKahler.mpull ((capped (coreRadius R) raw ∘ DiskBundle.val) ∘ coreMap M) b.kahlerData w = modelAK P w := by
  have nh : ∀ᶠ x in 𝓝 w, x ∈ tube 1 :=
    (isOpen_lt channels.continuous.fst.norm continuous_const).eventually_mem hw
  have h : ((capped (coreRadius R) raw ∘ DiskBundle.val) ∘ coreMap M) =ᶠ[𝓝 w] raw ∘ lift R :=
    nh.mono (fun _ => cancel t hk hM)
  rw [TwistedAlmostKahler.mpull, diff_congr h, h.eq_of_nhds]
  exact liftAK ref hk hw (t.la _ (lift_mem hk hw)).smoothAt

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem snapshot
    (hc0 : c ≤ 1/100)
    (t : DoubleCornerChart δ raw) (ref : P.LocalModel δ R raw o b) (hk : coreRadius R * 10 < δ)
    (pos : DiskBundle.orient.PreservesOrientation o (capped (coreRadius R) raw ∘ DiskBundle.val))
    (aug : Augmented (capped (coreRadius R) raw) act tap (Taper.solder R tap) b b₂)
    (hR : 1 ≤ R)
    (mf : M.toContinuousLinearMap = (Taper.profile R tap 0).frame) :
    ∀ w ∈ tube c, LocalGeometry P act o b₂ (capped (coreRadius R) raw ∘ DiskBundle.val)
      (Solder.pull DiskBundle.val (Taper.solder R tap)) M w := by
  intro w hw
  have hc : c < 1 := hc0.trans_lt (by norm_num)
  have h₁ : w ∈ tube 1 := tube_mono hc.le hw
  let v := DiskBundle.val (coreMap M w)
  have hv : ‖v.1‖ < c := by
    change ‖(coreMap M w).diskCoordinate‖ < _
    rw [coreMap_z_norm M h₁]
    exact hw
  have hv10 : ‖v.1‖ < 10 := (hv.trans hc).trans (by norm_num)
  let d := Taper.profile R tap (DiskBundle.radius v)
  obtain ⟨mer,vol,frame⟩ := Taper.profile_center tap (r := DiskBundle.radius v) hR (hv.le.trans hc0)
  have fd : d.frame = M.toContinuousLinearMap := frame.trans mf.symm
  have sa := coreMap_sa M h₁
  have sv := DiskBundle.smooth_val (n := ⊤) (coreMap M w)
  have sc := ((t.capped (kp R) (by norm_num) hk.le).la _ hv10).smoothAt
  have sinc := sc.comp (f := DiskBundle.val) sv
  refine ⟨sinc.comp sa, ?_, ?_, ?_, ?_, ?_⟩
  · rw [diff_comp (sinc.of_le le_top) (sa.of_le le_top)]
    have hm : 0 < M.toContinuousLinearMap.det := by
      rw [mf]
      exact Taper.det_pos ..
    exact (pos _ (mem_univ _)).comp (coreMap_pos hm h₁)
  · -- Metric compatibility. Frozen taper solder is the radial solder d here.
    change Gram.pull (diff (capped (coreRadius R) raw ∘ DiskBundle.val ∘ coreMap M) w) _ = _
    rw [diff_comp (f := DiskBundle.val ∘ coreMap M) (x := w) (sc.of_le le_top)
      ((sv.comp sa).of_le le_top), DiskBundle.diff_val_comp, ← Gram.pull_pull]
    change Gram.pull (diff (coreMap M) w) (Riemannian.pull (capped (coreRadius R) raw) b₂.g v) = _
    rw [aug.pull _ hv10, Solder.metric, Gram.pull_pull]
    exact coreMap_metric M h₁ d vol mer fd
  · exact aug.inside _ ((hv.trans hc).le.trans (by norm_num))
  · intro ha
    rw [aug.ak]
    apply cal t ref (by linarith [kp R]) _ h₁
    have flat := aug.ready.resolve_left ha
    rw [mf,Taper.profile_start hR (Or.inl flat)]
    rfl
  · intro u
    change d.coframeMap v (diff DiskBundle.val (coreMap M w) (diff (coreMap M) w u)) = _
    rw [DiskBundle.diff_val]
    exact congrArg (fun L : E4 →L[ℝ] E4 => L u) (coreMap_solder M h₁ d vol mer fd)

end LocalModel
open LocalModel

public theorem exists_core_model (P : CornerProfile) (δ : ℝ) (hδ : 0 < δ) :
    ∃ toy : CoreModel, toy.Regular ∧
      ∀ᶠ R : ℝ in atTop,
        ∀ X : MeasuredManifold.{0} (Rn 4), ∀ o : Orientation X, ∀ b b₂ : HybridGeometry X, ∀ raw : AmbientCapPoint → X,
        ∀ act tap : ℝ, ∀ hot : Prop,
        DoubleCornerChart δ raw →
        P.LocalModel δ R raw o b →
        (let c := capped (Real.exp (-R) / 40) raw
         let inc := c ∘ DiskBundle.val
         Orientation.PreservesOrientation DiskBundle.orient o inc →
         Augmented c act tap (Taper.solder R tap) b b₂ →
         (act ≠ 1 → hot) →
         (∃ h : ℝ, Real.exp (-2 * R) ≤ toy.radiusFactor * h / 2 ∧
              RescaledCore toy R hot o b₂ inc h) ∧
         (act = 0 → Yamabe.Localization.InitialSolution.InitialCore o b₂ inc
            (Solder.pull DiskBundle.val (Taper.solder R tap)))) := by
  let c : ℝ := 1/100
  have hc : c ∈ Ioo (0:ℝ) 1 := by norm_num [c]
  obtain ⟨C,hC,bounds⟩ := Taper.frame_core_bounds
  refine ⟨coreModel P c (max C 1),coreModel_valid P hc (le_max_right ..),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually
      (gt_mem_nhds (lt_min hδ (half_pos hc.1)))] with R hR hsmall
  intro X o b b₂ raw act tap hot tapp ref c₀ inc pos aug ready
  obtain ⟨h,hh,short,M,mFrame,mNorm,mSymm⟩ := bounds R hR tap
  have hpos : 0 < h := (Real.exp_pos _).trans_le hh.1
  have hδR := (lt_min_iff.mp hsmall).1
  have hcR := (lt_min_iff.mp hsmall).2
  have hk : coreRadius R * 10 < δ := by
    unfold coreRadius; linarith [Real.exp_pos (-R)]
  have snap : ∀ w ∈ tube c, LocalGeometry P act o b₂ inc
      (Solder.pull DiskBundle.val (Taper.solder R tap)) M w :=
    snapshot le_rfl tapp ref hk pos aug hR mFrame
  have hi : 1 - act ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr aug.act_mem.2, sub_le_self _ aug.act_mem.1⟩
  refine ⟨⟨h,?_, ⟨hpos,hh.2⟩, 1-act, hi, ?_, M,
    mNorm.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hpos.le),
    mSymm.trans (le_max_left ..), ?_⟩,?_⟩
  · change _ ≤ c * h / 2
    rw [show -2 * R = -R + -R by ring, Real.exp_add, mul_div_right_comm]
    exact mul_le_mul hcR.le hh.1 (Real.exp_pos _).le (half_pos hc.1).le
  · intro hi
    have ha : act ≠ 1 := Ne.symm (sub_ne_zero.mp hi)
    exact ⟨ready ha, short (aug.ready.resolve_left ha)⟩
  · intro w hw
    have s := snap w hw
    exact ⟨s.sa,s.pos,s.matches⟩
  · intro ha
    exact birth hc.1 (ha ▸ zero_ne_one) snap

end

end Yamabe.Surgery.Drilling.CoreGeometry

end OAI

namespace OAI

/-!
Physical pockets on the augmented stage. A single toy handles all paths
and all large levels. During the taper, core identifications needn't vary
continuously with time.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Yamabe.Manifolds Yamabe.TorusCap Yamabe.Localization Yamabe.Localization.Holonomy
open Filter
open scoped Yamabe.NormedInstances

namespace Yamabe.Surgery.Drilling

public theorem exists_core_model (P : CornerProfile) (δ : ℝ) (hδ : 0 < δ) :
    ∃ toy : CoreModel, toy.Regular ∧
      ∀ᶠ R : ℝ in atTop,
        ∀ X : MeasuredManifold.{0} (Rn 4), ∀ o : Orientation X, ∀ b b₂ : HybridGeometry X, ∀ raw : AmbientCapPoint → X,
        ∀ act tap : ℝ, ∀ hot : Prop,
        DoubleCornerChart δ raw →
        P.LocalModel δ R raw o b →
        (let c := capped (Real.exp (-R) / 40) raw
         let inc := c ∘ DiskBundle.val
         Orientation.PreservesOrientation DiskBundle.orient o inc →
         Augmented c act tap (Taper.solder R tap) b b₂ →
         (act ≠ 1 → hot) →
         (∃ h : ℝ, Real.exp (-2 * R) ≤ toy.radiusFactor * h / 2 ∧
              RescaledCore toy R hot o b₂ inc h) ∧
         (act = 0 → Yamabe.Localization.InitialSolution.InitialCore o b₂ inc
            (Solder.pull DiskBundle.val (Taper.solder R tap)))) :=
  CoreGeometry.exists_core_model P δ hδ

end Yamabe.Surgery.Drilling

end OAI

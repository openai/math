module

public import OAI.Yamabe.Surgery.Drilling.AssemblyPatch
public import OAI.Yamabe.PairedFillings.Compatibility
public import OAI.Yamabe.Surgery.Drilling.GlueChartMaps
public import OAI.Yamabe.Localization.CapReplacementDef
import OAI.Yamabe.Surgery.Drilling.TaperProfileIdentities
import OAI.Yamabe.TorusCap.DiskBundle.Space
import OAI.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.Gram.Basic
public import OAI.Yamabe.Localization.GeometryPath
public import OAI.Yamabe.Surgery.ReferenceGeometry
import OAI.Yamabe.Surgery.Drilling.FlatAnnulus
import OAI.Yamabe.Surgery.Drilling.HolonomyTransfer
import OAI.Yamabe.Surgery.Drilling.LocalCoreModel
import OAI.Yamabe.Surgery.Drilling.AssemblyEstimates
import OAI.Yamabe.Localization.GeometricInequalitiesBasic
import OAI.Yamabe.Localization.CutoffProperties
public import OAI.Yamabe.NormedInstances.Basic

/-!
The endpoint of the interpolation agrees with the standard cap and collar.
Transport along the path identifies the coframes used in the two gluings.
-/

namespace OAI

set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Surgery.Drilling.Assembly

open Set Filter Topology MeasureTheory
open Manifolds Monopole _root_.OAI.Yamabe.Localization TorusCap
open scoped Yamabe.NormedInstances

namespace PatchData.Valid
open DrillingDomain
open ContinuousLinearMap

variable {s : PairedFillings} {k : PatchData (s.filling .old)} (v : k.Valid (s.orientation .old))
variable (ok : s.Compatible) (align : ChartCompatibility s k.c)

private theorem little {w : AmbientCapPoint} (hw : ‖w.1‖ ≤ 5 / 4) : w ∈ disk 10 :=
  lt_of_le_of_lt hw (by norm_num)

private theorem cap_small (x : DiskBundle) : ‖(DiskBundle.val x).1‖ ≤ 5 / 4 :=
  (show ‖(DiskBundle.val x).1‖ ≤ 1 from x.1.2).trans (by norm_num)

/-- From collar coordinates into disk model coordinates. -/
private abbrev shell (x : ℝ × Tor3) : AmbientCapPoint :=
  DiskBundle.markedPolar .old (1 - x.1, x.2)

private theorem shell_smooth : Smooth 1 shell := by
  exact (tube_identities.sm_cyl .old).comp tube_identities.sm_revR

/-- Agreement on collar: pullback metric is the fixed cylinder. -/
private theorem shell_hex (x : ℝ × Tor3) (hx : |x.1| < 1 / 4) :
    hexBase.g x = Gram.pull (diff shell x)
      (Solder.metric (DiskBundle.ambient .old) (shell x)) := by
  have h : 3 / 5 ≤ 1 - x.1 := by linarith [(abs_lt.mp hx).2]
  exact (coframe_identities.metric_collar .old (z := x) h).symm

private theorem diff_cap (k : PatchData (s.filling .old)) (x : DiskBundle) :
    diff (k.c ∘ DiskBundle.val) x = diff k.c (DiskBundle.val x) := by
  have sa := (k.localDiffeomorphismAt (little (cap_small x))).smoothAt
  rw [diff_comp (sa.of_le le_top) DiskBundle.smooth_val.smoothAt, DiskBundle.diff_val, comp_id]

include v

private theorem f_end {w : AmbientCapPoint} (hw : ‖w.1‖ ≤ 5 / 4) :
    k.f 1 w = DiskBundle.ambient .old w :=
  Taper.solder_end v.one_le (by norm_num [yaw]) hw

private theorem metric_end {w : AmbientCapPoint} (hw : ‖w.1‖ ≤ 5 / 4) :
    Gram.pull (diff k.c w) ((k.out 1).g (k.c w)) =
      Solder.metric (DiskBundle.ambient .old) w := by
  refine (k.pull_patch k.g k.f 1 (little hw)).trans ?_
  unfold Solder.metric
  rw [v.f_end hw]

private theorem cut_end {w : AmbientCapPoint} (hw : ‖w.1‖ ≤ 5 / 4) :
    (k.out 1).σ (k.c w) = 0 := by
  rw [(v.augmented 1).inside w (hw.trans (by norm_num)), act_one (by norm_num), sub_self]

include align

private theorem right :
    (drumBase .old).Matches (k.out 1) (s.glue .old).right := by
  rw [align.right]
  intro x
  refine ⟨?_, (v.cut_end (cap_small x)).symm, fun h => (lt_irrefl (0 : ℝ) h).elim⟩
  rw [Function.comp_apply, diff_cap]
  exact (v.metric_end (cap_small x)).symm

include ok in
private theorem tube (x : ℝ × Tor3) (hx : x ∈ (s.glue .old).tube.domain) :
    hexBase.MatchesAt (k.out 1) (s.glue .old).tube.embedding x := by
  have hsmall : |x.1| < 1 / 4 := by
    have h := hx.1
    rw [Tube.span, (s.glue .old).tube_side, ← (s.glue .old).leftTube_width,
        ok.left_collar, ok.width] at h
    exact abs_lt.mpr h
  have hw : ‖(shell x).1‖ ≤ 5 / 4 := by
    rw [shell, ← DiskBundle.radius, DiskBundle.radius_markedPolar]
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hsmall
    change |1 - x.1| ≤ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show _ = k.c ∘ shell from align.tube]
  refine ⟨?_, (v.cut_end hw).symm, fun h => (lt_irrefl (0 : ℝ) h).elim⟩
  have sa := (k.localDiffeomorphismAt (little hw)).smoothAt
  rw [diff_comp (sa.of_le le_top) shell_smooth.smoothAt, Function.comp_apply,
      ← Gram.pull_pull, v.metric_end hw]
  exact shell_hex x hsmall

/-- Agreement of taper coframe at t with the coframe obtained
via transport from the final cap marking. -/
private theorem cap_eq :
    let j := (s.glue .old).right
    ∀ t x, Solder.pull DiskBundle.val (k.f t) x =
      DiskBundle.coframe .old x ∘L (diff j x).inverse ∘L k.send k.g k.f t (j x) ∘L diff j x := by
  -- Conjugate into chart coordinates; there our transport is via the frames.
  rw [align.right]
  dsimp only
  intro t x
  have hw := little (cap_small x)
  have hx : k.c (DiskBundle.val x) ∈ k.zone 10 := ⟨_, hw, rfl⟩
  change k.f t _ ∘L diff DiskBundle.val x = _
  rw [DiskBundle.diff_val, comp_id, diff_cap, Function.comp_apply,
      DiskBundle.coframe, ← v.f_end (cap_small x),
      ← k.frame_c k.f 1 hw, comp_assoc, ← comp_assoc (diff k.c _),
      (k.diff_inv hw).self_comp_inverse, id_comp, ← comp_assoc,
      v.patchable.frame_send t hx, k.frame_c k.f t hw]

end PatchData.Valid

/-- Given compatibility between the cap chart and the surgery marking,
package the drilled path (and its tangent transports) as a `InitialCapMatching`. -/
public theorem PatchData.Valid.exists_initialCapMatching
    {s : PairedFillings} {k : PatchData (s.filling .old)} (v : k.Valid (s.orientation .old))
    (ok : s.Compatible) (align : ChartCompatibility s k.c) :
    ∃ d : InitialCapMatching s, d.b₂ = k.out ∧
      ∀ t, d.capFrame t = Solder.pull DiskBundle.val (Taper.solder k.scale (yaw t)) := by
  exact ⟨{
    b₂ := k.out
    good := v.regularFamily_out
    right := v.right align
    tube := v.tube ok align
    capFrame := fun t => Solder.pull DiskBundle.val (k.f t)
    transFrame := k.send k.g k.f
    trans_iso := v.patchable.send_iso
    trans_smooth := v.patchable.send_smooth
    trans_one := v.patchable.send_one
    cap_eq := v.cap_eq align
  }, rfl, fun _ => rfl⟩

end Yamabe.Surgery.Drilling.Assembly

end

end OAI

namespace OAI

/-!
## Drilling with uniform estimates

Choose the local model and bounds before the scale. For sufficiently large
scale the reference geometry supplies an interpolation with the required
matching on the seam, energy bounds and annular holonomy estimates.
-/

set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Surgery.Drilling.Assembly

open Set Filter Topology MeasureTheory
open Manifolds Monopole _root_.OAI.Yamabe.Localization TorusCap
open scoped Yamabe.NormedInstances

public theorem _root_.OAI.Yamabe.Surgery.Drilling.exists_drilling_geometry (B ν : ℝ)
    (hB : 1 ≤ B) (U : ReferenceConstants) :
    ∃ model : Holonomy.CoreModel, model.Regular ∧ ∃ C : ℝ, B ≤ C ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ R in atTop,
        ∀ s : PairedFillings, s.Compatible →
          ∀ b raw, ReferenceGeometry (s.orientation .old) b B ν U R raw →
            ChartCompatibility s (capped (Real.exp (-R) / 40) raw) →
              Nonempty (GeometryPath s model B ν C R e) := by
  obtain ⟨C, hCB, hCC, hcost⟩ := costs B U.bound hB U.one_le
  obtain ⟨model, hmodel, hcore⟩ := exists_core_model U.profile U.radius U.radius_pos
  refine ⟨model, hmodel, C, hCB, ?_⟩
  intro e he
  filter_upwards [
    hcost e he, hcore, annulus U.profile U.radius_pos, scales U.radius_pos U.pos he
  ] with R hcost hcore hcorr hs
  rcases hs with ⟨hR, hrad, hε⟩
  intro s ok b raw ref align

  -- Rescale the reference chart to match the corner of the old filling.
  let k : PatchData (s.filling .old) :=
    ⟨⟨capped (Real.exp (-R) / 40) raw, align.cornerChart⟩, R, b ∘ depth U.maxDepth⟩
  have dmax : 1.01 ≤ U.maxDepth := le_trans (by norm_num) U.depth
  have sm_depth : Smooth ⊤ (depth U.maxDepth) := .of_contDiff (depth_cd _)
  have v : k.Valid (s.orientation .old) := {
    one_le := hR
    good := ref.good.reparam sm_depth
    pure := fun t => ref.pure _
    initial := fun t _ hw =>
      ((ref.corner _).capped_flat ref.cornerChart hR hrad _ hw).1 }
  obtain ⟨d, db, df⟩ := v.exists_initialCapMatching ok align

  -- Flatness persists during activation and tapering.
  let scale (t : ℝ) := Real.exp (-depth U.maxDepth t * R)
  have scalePos (t) : 0 < scale t := Real.exp_pos _
  have slack : Real.exp (-U.slack * R) ≤ e := hε.trans (half_le_self he.le)
  have cst := hcost (s.filling .old) k _ rfl v
  have flat {t} (ht : 1 / 4 ≤ t) : (k.out t).VanishingTransitionMarker ν C (scale t) e := by
    unfold scale
    rw [depth_late _ ht]
    apply (cst t (ref.bound _)).2 (ref.volume _) ν
    change (b (depth U.maxDepth t)).VanishingTransitionMarker _ _ _ _
    rw [depth_late _ ht]
    -- The terminal ReferenceGeometry has this property with slack at most e/2.
    exact ref.terminal.mono le_rfl hε (Real.exp_pos _).le

  -- The augmentation properties suffice for core and annulus.
  have pok (t : ℝ) := hcore (s.filling .old) (s.orientation .old) (k.geometry t) (k.out t) raw
    (act t) (yaw t) (t < 3 / 4)
    ref.cornerChart (ref.corner (depth U.maxDepth t))
    (by
      rw [← align.right]
      exact ok.right .old)
    (v.augmented t)
    (by
      intro hot
      by_contra! h
      apply hot
      exact act_one ((by norm_num : (1 : ℝ) / 2 ≤ 3 / 4).trans h))
  rw [← align.right] at pok
  have cor (t : ℝ) := hcorr s raw ref.cornerChart align (k.geometry t) (k.out t)
    (ref.corner (depth U.maxDepth t)) _ _ (v.augmented t)

  refine ⟨{
    toInitialCapMatching := d
    scale := scale
    continuous_scale := (((sm_depth).continuous.neg).mul continuous_const).rexp
    small := ?_
    bound := ?_
    strong := ?_
    exact_zero := ?_
    flat := ?_
    initialCore := ?_
    coreHolonomy := ?_
    annulus := ?_ }⟩
  · intro t
    exact ⟨scalePos t,
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (depth_mem dmax t).1) (le_trans zero_le_one hR))⟩
  · intro t
    rw [db]
    exact (cst t (ref.bound _)).1
  · intro t
    rw [db]
    -- GeometricEstimates for all t: either undrilled ReferenceGeometry, or late geometry.
    rcases le_total t (1 / 4) with h | h
    · rw [v.early h]
      exact (ref.strong _ (depth_mem dmax t)).mono hCC slack (scalePos t).le
    · exact (flat h).strong
  · rw [db, v.early (by norm_num)]
    change (b (depth U.maxDepth 0)).FullyCalibrated _ _ (Real.exp (-depth U.maxDepth 0 * R)) _
    rw [depth_zero]
    exact ref.initial.mono hCC slack (Real.exp_pos _).le
  · rw [db]
    exact flat (by norm_num)
  · rw [db, df]
    -- Initial model: no activation at the start.
    exact (pok 0).2 (act_zero (by norm_num))
  · intro t
    rw [db, df]
    -- At any time, connect the core to the outer annulus.
    obtain ⟨h, hr, hh⟩ := (pok t).1
    exact (cor t).2 model hmodel _ h hh hr
  · rw [db]
    -- Terminal annulus to surgery cross-section.
    exact (cor 1).1 (by unfold yaw; norm_num)

end Yamabe.Surgery.Drilling.Assembly

end

end OAI

module

public import OAI.Yamabe.Surgery.Drilling.GlueCornerData
public import OAI.Yamabe.Surgery.Drilling.GlueChartMaps
public import OAI.Yamabe.PairedFillings.Compatibility
import OAI.Yamabe.Surgery.Drilling.GlueCoordinateChartIdentities
import OAI.Yamabe.Surgery.Drilling.GlueCutData
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import OAI.Yamabe.Manifolds.Glue.Cut
import OAI.Yamabe.Manifolds.Tube.Boundary
import OAI.Yamabe.Manifolds.Tube.Collar
import OAI.Yamabe.Manifolds.FiniteProducts
public import OAI.Yamabe.Surgery.Drilling.GlueCorner

/-!
Cutting out the old cap gives a common exterior. The two collar identifications
induce compatible orientations on the old and new fillings.
-/

namespace OAI

namespace Yamabe.Surgery.Drilling

open CornerGluing

open Manifolds TorusCap

section

variable {X Y E : MeasuredManifold.{0} (Rn 4)} {c : AmbientCapPoint → X} {f : X ≃ Y}
  {o : Orientation X} {g : Glue E DiskBundle X Tor3}

private theorem right_cut (hc : CornerChart 10 c) (p : Slope) :
    Glue.Right (DiskBundle.tube p) (cutTube hc p) (cap c) where
  rightTube_side := rfl
  tube_side := rfl
  width := rfl
  regular_rightTube := tube_identities.good p
  regular_tube := cutTube_good (fun q _ hv => ⟨_, tube_identities.invLA_cyl q hv⟩) hc p
  smooth := smooth_cap hc
  closed := closed_cap hc
  inverse := by
    have hi := Function.leftInverse_invFun (cap_injective hc)
    exact ⟨_, hi, smoothOn_cap_inv hc hi⟩
  eq := cutTube_agrees hc p
  neg _ := cutTube_no hc p
  nhds _ := nhds_of_not_seam hc

private theorem new_gluing {j : ℕ} (hc : CornerChart 10 c)
    (hd : (cornerSurgery j 10 c).IsSurgeryMarking f)
    (hg : g.Regular) (htube : g.tube = cutTube hc .old)
    (hright : g.right = cap c) :
    ∃ g' : Glue E DiskBundle Y Tor3, g'.Regular ∧ g'.leftTube = g.leftTube ∧ g'.rightTube = DiskBundle.tube (.new j) := by
  have hc' := cornerChart_changed j hc hd
  -- Transport the exterior by f. Away from the cap interior,
  -- including on the seam, it's a local diffeomorphism.
  obtain ⟨g', hg', hr', _, _, hl', _⟩ :=
    hg.transport (right_cut hc' (.new j)) f.bijective
      (by rw [htube]; rfl)
      (by rw [htube]; exact fun _ hv => map_cut j hc hd hv)
      (by rw [hright]; exact fun x => (cap_iff j c f x).symm)
      (by
        rw [hright, htube]
        intro x hx
        exact hd.mark_localDiffeomorphismAt x (hx.elim (off_core j) (seam_off_core j hc .old)))
  exact ⟨g', hg', hl', hr'⟩

private theorem old_orientation (hc : CornerChart 10 c) (ho : o.Regular)
    (hor : ∀ w : AmbientCapPoint, ‖w.1‖ ≤ 1 → o.pull c w = DiskBundle.orientation)
    (hg : g.Regular) (hr : g.rightTube = DiskBundle.tube .old) (hright : g.right = cap c) :
    ∃ oE : Orientation E, oE.Regular ∧ DiskBundle.orient.Regular ∧ g.Oriented oE DiskBundle.orient o threeTorusOrientation := by
  have hpull : o.pull g.right = DiskBundle.orient := by
    rw [hright]
    funext u
    have hdiff : diff (cap c) u = diff c (DiskBundle.val u) := by
      have hs : SmoothAt 1 c (DiskBundle.val u) := (hc.la _ (val_small u)).smoothAt.of_le le_top
      rw [cap, diff_comp hs (DiskBundle.smooth_val u), DiskBundle.diff_val]
      rfl
    change (Fredholm.LinearOrientation.cmap (diff (cap c) u)).symm (o (cap c u)) = DiskBundle.orientation
    rw [hdiff]
    exact hor (DiskBundle.val u) u.1.2
  -- Pull back via both inclusions; the cap pullback was computed above,
  -- so the common seam marking's orientation is read off on the cap.
  have hcut := hg.orien_cut ho
  rw [hpull] at hcut
  obtain ⟨hE, hD, hp⟩ := hcut
  refine ⟨_, hE, hD, ?_⟩
  have he : g.tube.orien o = threeTorusOrientation := by
    rw [← hp.rightTube.orien_eq, hr]
    exact (coframe_identities.tube_pos .old).orien_eq
  rwa [he] at hp

end

public theorem realize_pairedFillings
    (X Y : MeasuredManifold.{0} (Rn 4))
    [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
    [Boundaryless Y] [CompactSpace Y] [ConnectedSpace Y]
    {j : ℕ} {r k : ℝ} {raw : AmbientCapPoint → X} {o : Orientation X} {f : X ≃ Y}
    (ht : DoubleCornerChart r raw)
    (hd : (cornerSurgery j r (capped 1 raw)).IsSurgeryMarking f)
    (ho : o.Regular)
    (hk : 0 < k) (hs : k * 10 ≤ r)
    (hor : ∀ w : AmbientCapPoint, ‖w.1‖ ≤ 1 → o.pull (capped k raw) w = DiskBundle.orientation)
    (P : ℕ → (X Y : MeasuredManifold.{0} (Rn 4)) → Orientation X → (AmbientCapPoint → X) → Prop)
    (hP : ∀ s : PairedFillings, s.Compatible → ∀ raw : AmbientCapPoint → s.filling .old, ChartCompatibility s (capped k raw) →
      P s.index (s.filling .old) (s.filling .new) (s.orientation .old) raw) :
    P j X Y o raw := by
  -- Cut and orient the pair at scale k.
  have hc := ht.capped hk (by norm_num) hs
  have hd₀ := isSurgeryMarking_scale j hd hk hs
  obtain ⟨E, g, hcompact, hg, hr, htube, hright⟩ := (right_cut hc .old).cut
  obtain ⟨g', hg', hl', hr'⟩ := new_gluing hc hd₀ hg htube hright
  obtain ⟨oE, hE, hD, hp⟩ := old_orientation hc ho hor hg hr hright
  have hlp' : g'.leftTube.Oriented oE threeTorusOrientation := hl'.symm ▸ hp.leftTube
  have hrp' : g'.rightTube.Oriented DiskBundle.orient threeTorusOrientation := hr'.symm ▸ coframe_identities.tube_pos (.new j)
  obtain ⟨o', ho', hp'⟩ := hg'.orien_join hE hD hlp' hrp'

  -- Use the same exterior for both gluings.
  let s : PairedFillings := {
    index := j
    exterior := E
    filling := FillingSide.rec X Y
    exteriorOrientation := oE
    orientation := FillingSide.rec o o'
    exteriorCollar := g.leftTube
    glue := FillingSide.rec g g'
    compact_exterior := hcompact
    connected_exterior := hg.connected_left
    boundary_charts := hg.regular_leftTube.half hg.covers_left
    compact := FillingSide.rec
      (inferInstanceAs (CompactSpace X)) (inferInstanceAs (CompactSpace Y))
    connected := FillingSide.rec
      (inferInstanceAs (ConnectedSpace X)) (inferInstanceAs (ConnectedSpace Y))
    boundaryless := FillingSide.rec (inferInstanceAs (Boundaryless X)) (inferInstanceAs (Boundaryless Y))
  }
  have hok : s.Compatible := {
    exterior_oriented := hE
    oriented := FillingSide.rec ho ho'
    exterior_collar := hg.regular_leftTube
    covers := hg.covers_left
    side := g.leftTube_side
    width := g.leftTube_width.trans (congrArg Tube.width htube)
    glue := FillingSide.rec hg hg'
    left_collar := FillingSide.rec rfl hl'
    right_collar := FillingSide.rec hr hr'
    left := FillingSide.rec hp.left hp'.left
    right := FillingSide.rec hp.right hp'.right
    positive_exterior_collar := hp.leftTube
    positive_filling_collar := FillingSide.rec hp.tube hp'.tube
  }
  exact hP s hok raw ⟨hc, hright, congrArg Tube.embedding htube⟩

end Yamabe.Surgery.Drilling

end OAI

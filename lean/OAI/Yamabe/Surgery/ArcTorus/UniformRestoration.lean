module

public import OAI.Yamabe.Surgery.ArcTorus.RestorationBand
public import OAI.Yamabe.Surgery.BlockGeometry.Compatibility
import OAI.Yamabe.Surgery.BlockGeometry.Existence
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.BlockPoint.SeamStep
import OAI.Yamabe.Surgery.BlockPoint.Area
import OAI.Yamabe.Surgery.HardyPoint.Bounds
import OAI.Yamabe.Surgery.HardyPoint.PointIdentities
import OAI.Yamabe.Surgery.CalibrationTorsion
import OAI.Yamabe.Surgery.CalibrationPullback
import OAI.Yamabe.Surgery.CoframePairIdentities
import OAI.Yamabe.Surgery.ProductGeometry.SurfacePants
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.ProductDifferential
import OAI.Yamabe.Surgery.ArcTorus.RestorationCollar

namespace OAI

/-!
# The arc band restored

## Overlay of the restoration collars

On both sides of each join, use the slow collar recipe in join
coordinates. We verify that this gives ambient germs on the whole
closed block. We also extract the new band formula for the arc twist.
-/

noncomputable section

namespace Yamabe.Surgery.ArcTorus.Restoration

open Set Filter Topology BlockPoint Manifolds ProductGeometry

open BlockGeometry (BlockFamily)
variable {z : CornerCoord} {w : BlockFamily}

/-! ### Charts -/

def strip (j : JoinId) : CornerCoord → CollarProduct :=
  Prod.map id (Pants.cuff j.1)

theorem join_factor (b j) : joinMap b j = xMap b ∘ strip j := by
  cases b <;> rfl

theorem localDiffeomorphismAt_strip (j) (hz : z ∈ joinBox) : LocalDiffeomorphismAt ⊤ (strip j) z :=
  LocalDiffeomorphismAt.prodMap LocalDiffeomorphismAt.id (Pants.cuff_invLocalDiffeomorphismAt j.1 hz.2).localDiffeomorphismAt

theorem localDiffeomorphismAt_reorder (b z) : LocalDiffeomorphismAt ⊤ (reorder b) z := by
  cases b
  · exact LocalDiffeomorphismAt.swap
  · exact LocalDiffeomorphismAt.id

theorem diff_reorder_false (z) :
    diff (reorder false) z =
      (ContinuousLinearEquiv.prodComm ℝ (ℝ×ℝ) (ℝ×ℝ)).toContinuousLinearMap :=
  diff_swap z

theorem localDiffeomorphismAt_join (b j) (hz : z ∈ joinBox) : LocalDiffeomorphismAt ⊤
    (joinMap b j) z :=
  LocalDiffeomorphismAt.comp (localDiffeomorphismAt_sectorMap _ (reorder_box _ hz)) (localDiffeomorphismAt_reorder _ _)

theorem invert_join (b j) (hz : z ∈ joinBox) : (diff (joinMap b j) z).IsInvertible :=
  ⟨((localDiffeomorphismAt_join b j hz).of_le le_top).diffEquiv, rfl⟩

/-- Read a product in either strip or pants coordinates. -/
theorem strip_iff (b j) (hz : z ∈ joinBox) (w : BlockFamily) (D : ℝ)
    (f g : SurfaceCalibration (ℝ × ℝ)) :
    SignedCalibration.pullFamily (xMap b) w D (strip j z) = SurfaceCalibration.prod f g ↔
      SignedCalibration.pullFamily (joinMap b j) w D z = SurfaceCalibration.prod f (g.pull (diff (Pants.cuff j.1) z.2)) := by
  have hs := (localDiffeomorphismAt_strip j hz).of_le (show (1:ℕ∞) ≤ ⊤ from le_top)
  have hx : LocalDiffeomorphismAt ⊤ (xMap b) (strip j z) := by
    cases b
    · exact localDiffeomorphismAt_secondMap _ hz.1
    · exact localDiffeomorphismAt_firstMap _ hz.1
  have hd : diff (strip j) z =
      (ContinuousLinearMap.id ℝ (ℝ×ℝ)).prodMap (diff (Pants.cuff j.1) z.2) := by
    have h := ((Pants.cuff_invLocalDiffeomorphismAt j.1 hz.2).of_le (show (1:ℕ∞) ≤ ⊤ from le_top)).smoothAt
    rw [strip, diff_prodMap smoothAt_id h, diff_id]
  unfold SignedCalibration.pullFamily SignedCalibration.pullField
  rw [join_factor, diff_comp (hx.of_le le_top).smoothAt hs.smoothAt, Function.comp_apply, SignedCalibration.pull_comp]
  have hi : (diff (strip j) z).IsInvertible := ⟨hs.diffEquiv, rfl⟩
  have eq : (SurfaceCalibration.prod f g).pull (diff (strip j) z) =
      SurfaceCalibration.prod f (g.pull (diff (Pants.cuff j.1) z.2)) := by
    rw [hd, SurfaceCalibration.pull_prodMap, SurfaceCalibration.pull_id]
  rw [← eq]
  exact (SignedCalibration.pull_injective hi).eq_iff.symm

theorem sector_join (b j) (hz : z ∈ joinBox) (w : BlockFamily) (D : ℝ) :
    SignedCalibration.pullFamily (joinMap b j) w D z =
      (SignedCalibration.pullFamily (sectorMap (joinSector b j)) w D (reorder b z)).pull (diff (reorder b) z) := by
  unfold SignedCalibration.pullFamily SignedCalibration.pullField
  rw [joinMap, diff_comp ((localDiffeomorphismAt_sectorMap _ (reorder_box b hz)).of_le le_top).smoothAt
      ((localDiffeomorphismAt_reorder b z).of_le le_top).smoothAt, Function.comp_apply, SignedCalibration.pull_comp]

variable {S R δ : ℝ}

/-! ### Extension of the old band formula -/

theorem depths (y : Pants) (h : δ ≤ y.boundary) (i : Fin 3) :
    δ ≤ Pants.depth i y :=
  h.trans (Finset.inf'_le (fun i => Pants.depth i y) (Finset.mem_univ i))

theorem old_pinchedCollar (pre : BandConditions S R δ w) (b j)
    (hb : z ∈ joinBox) (hx : z.1.1 ∈ activeInterval S R) (hp : z.2.1 ∈ Icc 0 δ) :
    ∀ᶠ t in 𝓝 z, ∀ D, SignedCalibration.pullFamily (joinMap b j) w D t =
      SurfaceCalibration.prod (cusp t.1.1) (pinchedCollar (ToricCorner.thin R 1) t.2.1) := by
  cases b
  case true =>
    exact pre.join_second (joinSector true j) z rfl rfl j.prop hx hp
  have he := pre.join_first (joinSector false j) (reorder false z)
    rfl j.prop rfl hp hx
  filter_upwards [(continuous_reorder false).continuousAt.eventually he,
      (CornerCoord.isOpen_box _).mem_nhds hb] with t ht hb' D
  rw [sector_join _ _ hb']
  rw [show SignedCalibration.pullFamily (sectorMap (joinSector false j)) w D (reorder false t) =
    SurfaceCalibration.prod (pinchedCollar (ToricCorner.thin R 1) t.2.1) (cusp t.1.1) from ht D]
  rw [diff_reorder_false, SurfaceCalibration.pull_prod_swap]

theorem old_base (band : PreBand S R w) (b j)
    (hb : z ∈ joinBox) (hx : z.1.1 ∈ activeInterval S R) (hp : 0 ≤ z.2.1) :
    ∀ᶠ t in 𝓝 z, ∀ D, SignedCalibration.pullFamily (joinMap b j) w D t = baseline R t := by
  obtain ⟨δ, pre⟩ := band
  have hc : ContinuousAt (fun t : CornerCoord => t.2.1) z := by fun_prop
  rcases le_total z.2.1 δ with h|h
  · have lt : |z.2.1| < convertWidth :=
      (abs_of_nonneg hp).trans_lt (h.trans_lt pre.upper)
    filter_upwards [old_pinchedCollar pre b j hb hx ⟨hp, h⟩,
        hc.abs.eventually (eventually_lt_nhds lt)] with t ht hlt D
    rw [ht D, baseline, converted_pinchedCollar (ToricCorner.thin_pos _ _) hlt.le]
  · have hd : δ ≤ (strip j z).2.boundary :=
      h.trans_eq (Pants.boundary_cuff _ hb.2).symm
    have he := pre.face b (strip j z) hx (depths _ hd)
    filter_upwards [(localDiffeomorphismAt_strip j hb).continuousAt.eventually he,
        hc.eventually (eventually_gt_nhds (pre.lower.trans_le h)),
        (CornerCoord.isOpen_box _).mem_nhds hb] with t he hfar hb' D
    refine ((strip_iff b j hb' w D (cusp t.1.1) (pantsStatic (Pants.cuff j.1 t.2))).mp
      (he D)).trans ?_
    rw [baseline, pantsStatic_cuff _ hb'.2,
      converted_static (hfar.trans_le (le_abs_self _))]

/-! ### The overlay -/

open Classical in
def overlay (S R : ℝ) (w : BlockFamily) : BlockFamily := fun D y =>
  if y ∈ touched S R then
    epsilon (fun v => ∀ b j z, z ∈ zone S R → joinMap b j z = y →
      SignedCalibration.pull (diff (joinMap b j) z) v = collar S R z)
  else w D y

theorem overlay_out (w : BlockFamily) (D) {y} (hy : y ∉ touched S R) :
    overlay S R w D y = w D y := by
  rw [overlay, ite_eq_right hy]

namespace ScaleBounds

variable (room : ScaleBounds S R)
include room

theorem out_germ (w : BlockFamily) {y} (hy : y ∉ touched S R) :
    ∀ᶠ t in 𝓝 y, ∀ D, overlay S R w D t = w D t := by
  filter_upwards [room.closed.isOpen_compl.mem_nhds hy] with t ht D
  exact overlay_out _ _ ht

theorem overlay_zone (w : BlockFamily) (b j D) (hz : z ∈ zone S R) :
    SignedCalibration.pullFamily (joinMap b j) (overlay S R w) D z = collar S R z := by
  rw [SignedCalibration.pullFamily, SignedCalibration.pullField, overlay, ite_eq_left (zone_touched b j hz)]
  refine Classical.epsilon_spec (p := fun v => ∀ b' j' t, t ∈ zone S R →
    joinMap b' j' t = joinMap b j z →
    SignedCalibration.pull (diff (joinMap b' j') t) v = collar S R t) ?_ b j z hz rfl
  obtain ⟨v, hv⟩ := (SignedCalibration.pull_bijective (invert_join b j (room.box hz))).2 (collar S R z)
  refine ⟨v, ?_⟩
  intro b' j' t ht he
  obtain ⟨rfl, rfl, rfl⟩ := joinMap_injective (room.box ht) (room.box hz) he
  exact hv

/-- Even at points on the boundary of the zone the pulled-back calibration
agrees as an ambient germ. -/
theorem overlay_germ (band : PreBand S R w) (b j)
    (hz : z ∈ zone S R) (hp : 0 ≤ z.2.1) :
    ∀ᶠ t in 𝓝 z, ∀ D, SignedCalibration.pullFamily (joinMap b j) (overlay S R w) D t = collar S R t := by
  have hb := room.box hz
  have hc : ContinuousAt (fun t : CornerCoord => t.1.1) z := by fun_prop
  filter_upwards [old_base band b j hb hz.1 hp, (CornerCoord.isOpen_box _).mem_nhds hb,
    hc.eventually (eventually_gt_nhds (active_pos hz.1))] with t he hb' hx D
  by_cases ht : t ∈ zone S R
  · exact room.overlay_zone _ _ _ _ ht
  · rw [room.collar_off hx ht, SignedCalibration.pullFamily, SignedCalibration.pullField, overlay_out _ _ (room.outside hb' ht)]
    exact he D

/-! ### Reading off the restored band -/

theorem far {b} {t : CollarProduct} (h : 1 / 32 < t.2.boundary) :
    xMap b t ∉ touched S R := by
  rintro ⟨b', j, z, hz, he⟩
  have htag : b' = b := by
    rw [← block_joinMap b' j z, he]
    cases b <;> rfl
  subst b'
  have he' : Pants.cuff j.1 z.2 = t.2 := by
    cases b
    · exact congrArg (fun y => y.coordinates.1) he
    · exact congrArg (fun y => y.coordinates.2) he
  rw [← he', Pants.boundary_cuff _ (room.box hz).2] at h
  exact h.not_ge ((le_abs_self _).trans hz.2)

omit room in
theorem near {t : CollarProduct} (h : t.2.boundary ≤ 1 / 32) (hx : t.1.1 ∈ activeInterval S R)
    (hc : t.2 ∈ Pants.core) (he : t.2 ∉ Pants.band 0) :
    ∃ j z, z ∈ zone S R ∧ t = strip j z := by
  obtain ⟨i, hi⟩ := Pants.boundary_exists_band t.2 (h.trans_lt (by norm_num [Klein.width]))
  refine ⟨⟨i, ?_⟩, (t.1, Pants.inverseCollar i t.2), ⟨hx, ?_⟩, ?_⟩
  · rintro rfl; exact he hi
  · change |(Pants.inverseCollar i t.2).1| ≤ _
    rw [Pants.inverseCollar_fst _ _ hi, ← Pants.boundary_band _ _ hi,
      abs_of_nonneg ((Pants.core_boundary _).mp hc)]
    exact h
  · exact Prod.ext rfl (Pants.cuff_inverseCollar _ _ hi).symm

theorem post (band : PreBand S R w) :
    PostBand S R (overlay S R w) := by
  intro D b t hx hc he
  have ha := room.plateau_active hx
  rcases lt_or_ge (1 / 32) t.2.boundary with h|h
  · obtain ⟨δ, pre⟩ := band
    have hd : δ ≤ t.2.boundary :=
      pre.upper.le.trans ((show (1:ℝ)/128 ≤ 1/32 by norm_num).trans h.le)
    rw [overlay_out _ _ (room.far h), (pre.face b t ha (depths _ hd)).self_of_nhds D,
      pantsStatic_hyper ((show 2*convertWidth ≤ 1/32 by norm_num [convertWidth]).trans h.le)]
  · obtain ⟨j, z, hz, rfl⟩ := near h ha hc he
    have hx' : z.1.1 ∈ plateau S R := hx
    apply (strip_iff b j (room.box hz) (overlay S R w) D
      (cusp z.1.1) (pantsHyper (Pants.cuff j.1 z.2))).mpr
    rw [room.overlay_zone _ _ _ _ hz, room.collar_plateau hx',
      pantsHyper_cuff _ (room.box hz).2]

end ScaleBounds
end Yamabe.Surgery.ArcTorus.Restoration

/-!
## Transfer of block geometry

The new recipe still provides the block package: transition identities,
bounds, and control of the high-torsion points. In particular, absent
a ramp box we only incur tiny torsion.
-/

namespace Yamabe.Surgery.ArcTorus.Restoration

open Set Filter Topology Manifolds BlockPoint BlockGeometry
variable {K η S R B C r : ℝ} {w : BlockFamily}

/-! ### The transition -/

theorem reflJoin_jet (z) :
    SmoothAt 1 reflJoin z ∧ ∀ v, diff reflJoin z v = (v.1, -v.2) := by
  let e := joinSeam ⟨1, by decide⟩
  have hs : e.sign = 1 := sign_joinSeam _
  have he : reflJoin = Prod.map id (mirror e) := by
    funext y
    change _ = (y.1, mirror e y.2)
    rw [mirror, hs, neg_smul, one_smul]
    rfl
  rw [he]
  have h := (invLocalDiffeomorphismAt_mirror e z.2).of_le (show (1:ℕ∞) ≤ ⊤ from le_top)
  refine ⟨(LocalDiffeomorphismAt.prodMap LocalDiffeomorphismAt.id h.localDiffeomorphismAt).smoothAt, fun v => ?_⟩
  rw [diff_prodMap smoothAt_id h.smoothAt, diff_id]
  change (v.1, diff (mirror e) z.2 v.2) = _
  rw [diff_mirror, hs, Int.cast_one, neg_one_mul]
  rfl

theorem ScaleBounds.diagram (room : ScaleBounds S R) (j) {z}
    (hz : z ∈ zone S R) (hp : z.2.1 = 0) :
    step (joinSeam j) ∘ joinMap false j =ᶠ[𝓝 z] joinMap true j ∘ reflJoin := by
  have h := step_sectorMap (joinSector false j) (x := reorder false z) hp (room.active_small hz.1)
  filter_upwards [(continuous_reorder false).continuousAt.eventually h] with t ht
  rw [next_joinSector, turn_joinSector] at ht
  exact ht

/-- There is also no support on the target if the source is untouched. -/
theorem ScaleBounds.step_outside (room : ScaleBounds S R)
    {e x} (hf : x ∈ firstFace e) (ho : x ∉ touched S R) :
    step e x ∉ touched S R := by
  rintro ⟨b, j, z, hz, he⟩
  have hf' : joinMap b j z ∈ secondFace e.dst := he.symm ▸ mapsTo_step e hf
  obtain ⟨rfl, rfl, hp⟩ := joinMap_secondFace (room.box hz) (active_pos hz.1) hf'
  have ht := zone_reflect hz
  have hp' : (reflJoin z).2.1 = 0 := by simp [reflJoin, hp]
  have hf'' : joinMap false j (reflJoin z) ∈ firstFace (joinSeam j) :=
    (joinMap_firstFace (room.box ht) (active_pos ht.1)).mpr ⟨rfl, rfl, hp'⟩
  apply ho
  refine ⟨false, j, _, ht, ?_⟩
  calc
    joinMap false j (reflJoin z) = _ := (invLocalDiffeomorphismAt_step hf'').eq.symm
    _ = stepInv (joinSeam j) (step (joinSeam j) x) := by
      have hd := (room.diagram j ht hp').eq_of_nhds
      rw [Function.comp_apply, Function.comp_apply, reflJoin_reflJoin, he] at hd
      exact congrArg _ hd
    _ = x := (invLocalDiffeomorphismAt_step hf).eq

theorem pull_square {a b : CornerCoord → BlockPoint} {f : BlockPoint → BlockPoint} {t}
    (ha : SmoothAt 1 a t) (hb : SmoothAt 1 b (reflJoin t)) (hf : SmoothAt 1 f (a t))
    (he : f ∘ a =ᶠ[𝓝 t] b ∘ reflJoin) (v : BlockFamily) (D) :
    (SignedCalibration.pullFamily f v D (a t)).pull (diff a t) =
      (SignedCalibration.pullFamily b v D (reflJoin t)).pull (diff reflJoin t) := by
  have h : f (a t) = b (reflJoin t) := he.eq_of_nhds
  unfold SignedCalibration.pullFamily SignedCalibration.pullField
  rw [← SignedCalibration.pull_comp, ← SignedCalibration.pull_comp, ← diff_comp hf ha,
    diff_congr he, diff_comp hb (reflJoin_jet t).1, h]

theorem MotionBound.transition (pace : MotionBound K η S R)
    (pack : UniformBounds B C η S R r w) (band : PreBand S R w)
    {e x} (hf : x ∈ firstFace e) :
    ∀ᶠ y in 𝓝 x, ∀ D,
      SignedCalibration.pullFamily (step e) (overlay S R w) D y =
        (overlay S R w D y).signed e.sign := by
  have hs := (invLocalDiffeomorphismAt_step hf).localDiffeomorphismAt
  by_cases ho : x ∉ touched S R
  · -- Both sides unchanged.
    filter_upwards [pack.step hf, pace.out_germ w ho,
      hs.continuousAt.eventually (pace.out_germ w (pace.step_outside hf ho))]
      with y he h1 h2 D
    rw [SignedCalibration.pullFamily, SignedCalibration.pullField, h1 D, h2 D]
    exact he D
  obtain ⟨b, j, z, hz, rfl⟩ := not_not.mp ho
  obtain ⟨rfl, rfl, hp⟩ := (joinMap_firstFace (pace.box hz) (active_pos hz.1)).mp hf
  -- Compare as germs in collar coordinates.
  have ha := localDiffeomorphismAt_join false j (pace.box hz)
  apply ha.localHomeomorphismAt.eventually_iff.mpr
  have hp' : (reflJoin z).2.1 = 0 := by simp [reflJoin, hp]
  have hc : ContinuousAt (fun t : CornerCoord => t.1.1) z := by fun_prop
  filter_upwards [pace.overlay_germ band false j hz hp.ge,
    continuous_reflJoin.continuousAt.eventually
      (pace.overlay_germ band true j (zone_reflect hz) hp'.ge),
    ha.continuousAt.eventually hs.eventually,
    (pace.diagram j hz hp).eventually_nhds,
    (CornerCoord.isOpen_box _).mem_nhds (pace.box hz),
    hc.eventually (eventually_gt_nhds (active_pos hz.1))]
    with t pullA pullB hs' he ht hx D
  rw [sign_joinSeam, SignedCalibration.signed, ite_eq_left (by decide : (0:ℤ) ≤ 1)]
  have ht' : reflJoin t ∈ joinBox := ⟨ht.1, (abs_neg _).trans_lt ht.2⟩
  apply SignedCalibration.pull_injective (invert_join false j ht)
  rw [pull_square ((localDiffeomorphismAt_join false j ht).of_le le_top).smoothAt
      ((localDiffeomorphismAt_join true j ht').of_le le_top).smoothAt (hs'.of_le le_top).smoothAt he, pullB D]
  exact (pace.reflected hx
    (ht.2.le.trans (by norm_num [Klein.width])) _ (reflJoin_jet t).2).trans (pullA D).symm

/-! ### Touched points -/

theorem area_join (b j) {z} (hz : z ∈ joinBox) :
    (BlockPoint.area (joinMap b j z)).pull (diff (joinMap b j) z) =
      productArea ProductGeometry.Cyl.area ProductGeometry.Cyl.area := by
  cases b
  case true => exact area_pull_sectorMap _ hz.1 hz.2
  have hb := reorder_box false hz
  rw [joinMap, diff_comp ((localDiffeomorphismAt_sectorMap _ hb).of_le le_top).smoothAt
    ((localDiffeomorphismAt_reorder false z).of_le le_top).smoothAt,
    Function.comp_apply, Alternating.pull_comp, area_pull_sectorMap _ hb.1 hb.2,
    diff_reorder_false, productArea_pull_swap]

theorem area_injective {L : TangentFiber BlockPoint →L[ℝ] TangentFiber BlockPoint}
    (hi : L.IsInvertible) :
    Function.Injective (Alternating.pull L : Alternating _ ℝ 2 → Alternating _ ℝ 2) := by
  apply Function.LeftInverse.injective (g := Alternating.pull L.inverse)
  intro
  rw [← Alternating.pull_comp, hi.self_comp_inverse, Alternating.pull_id]

def restorationBound (K : ℝ) : ℝ := 10000 * (K + 1)

theorem MotionBound.hardy_zone (pace : MotionBound K η S R) (w : BlockFamily) (b j D) {z}
    (hz : z ∈ zone S R) :
    HardyPoint (restorationBound K) (joinMap b j z) (overlay S R w D (joinMap b j z)).metric := by
  have hk : 0 ≤ 2*K := mul_nonneg (by norm_num) (zero_le_one.trans pace.ge)
  have hb := pace.box hz
  have h := pace.overlay_zone w b j D hz
  have h1 := pace.axis_fst hz
  have h2 := pace.axis_snd hz
  refine HardyPoint.mono ?_ (show 1000 * (2*K) ≤ restorationBound K by unfold restorationBound; linarith only [hk])
  cases b
  case true =>
    rw [← h] at h1 h2
    exact HardyPoint.via_sectorMap hk hb.1 hb.2 rfl h1 h2
  · rw [sector_join _ _ hb, diff_reorder_false] at h
    rw [← h] at h1 h2
    have hb' := reorder_box false hb
    exact HardyPoint.via_sectorMap hk hb'.1 hb'.2 rfl h2 h1

theorem MotionBound.at_touched (pace : MotionBound K η S R)
    (band : PreBand S R w)
    (D : ℝ) {x} (ht : x ∈ touched S R) (hc : x ∈ core) :
    BoundsAt K (restorationBound K) (overlay S R w) D x ∧ (overlay S R w D x).torsion.norm ≤ η := by
  obtain ⟨b, j, z, hz, rfl⟩ := ht
  have hb := pace.box hz
  have ha := localDiffeomorphismAt_join b j hb
  have germ := pace.overlay_germ band b j hz (joinMap_core hb hc)
  have point := germ.self_of_nhds D
  have hbound := pace.bound hz
  rw [← point] at hbound
  have hi := invert_join b j hb
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply (SignedCalibration.regular_pullFamily_iff ha).mp
    apply (pace.regular hz D).congr
    filter_upwards [continuous_snd.continuousAt.eventually germ] with z' hz'
    exact hz' _
  · apply area_injective hi
    rw [area_join _ _ hb, ← pace.area hz, ← point]
    rfl
  · exact (SignedCalibration.bound_pull hi _).mp hbound.1
  · exact pace.hardy_zone w b j D hz
  · rw [← SignedCalibration.torsion_pull hi]
    exact hbound.2

/-! ### Untouched points -/

/-- Ramps are positioned to the side of this modification. -/
theorem ScaleBounds.safe (room : ScaleBounds S R) {x} (hs : x ∈ safeBlock S R) :
    x ∉ touched S R := by
  rintro ⟨b, j, z, hz, rfl⟩
  have h : Pants.cuff j.1 z.2 ∈ Pants.band 0 ∨ Pants.cuff 0 z.1 ∉ Pants.band 0 ∨
      Pants.depth 0 (Pants.cuff 0 z.1) ≤ ToricCorner.thin R (0.55 * S) := by
    cases b <;> exact hs
  have hb := room.box hz
  rcases h with h | h | h
  · exact Set.disjoint_left.mp (Pants.disjoint_band _ _ j.prop)
      (Pants.cuff_mem_band _ hb.2) h
  · exact h (Pants.cuff_mem_band _ hb.1)
  · rw [Pants.depth_cuff _ hb.1] at h
    exact (room.past_ramp hz.1).not_ge h

theorem ScaleBounds.at_outside (room : ScaleBounds S R) {D x} (ho : x ∉ touched S R)
    (h : BoundsAt B C w D x) :
    BoundsAt B C (overlay S R w) D x := by
  have germ := room.out_germ w ho
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply h.reg.congr
    filter_upwards [continuous_snd.continuousAt.eventually germ] with z hz
    exact hz _
  · rw [overlay_out _ _ ho]; exact h.area
  · rw [overlay_out _ _ ho]; exact h.bound
  · rw [overlay_out _ _ ho]; exact h.hardy

/-! ### Reassembly -/

theorem weaken {D x} (h : BoundsAt B C w D x) (hb : 1 ≤ B)
    {B' C'} (hB : B ≤ B') (hC : C ≤ C') :
    BoundsAt B' C' w D x :=
  ⟨h.reg, h.area, h.bound.mono (zero_lt_one.trans_le hb) hB hC, h.hardy.mono hC⟩

theorem MotionBound.transfer (pace : MotionBound K η S R)
    (hb : 1 ≤ B) (pack : UniformBounds B C η S R r w) (band : PreBand S R w) :
    UniformBounds (max B K) (max C (restorationBound K)) η S R (min r Klein.width) (overlay S R w) := by
  constructor
  · intro D x hc
    by_cases ht : x ∈ touched S R
    · exact weaken (pace.at_touched band D ht hc).1 pace.ge (le_max_right _ _) (le_max_right _ _)
    · exact weaken (pace.at_outside ht (pack.point D hc)) hb (le_max_left _ _) (le_max_left _ _)
  · intro D x hc
    by_cases ht : x ∈ touched S R
    · exact .inl (pace.at_touched band D ht hc).2
    rcases pack.sectorBounds D hc with h|h
    · left; rw [overlay_out _ _ ht]; exact h
    right
    refine (h.mono (le_max_left C (restorationBound K))).congr ?_
    intro y hy
    exact congrArg SignedCalibration.metric (overlay_out w D (pace.safe hy.1)).symm
  · intro e x
    exact pace.transition pack band
  · intro D s z he h1 h2
    obtain ⟨h1r, h1b⟩ := lt_min_iff.mp h1.2
    obtain ⟨h2r, h2b⟩ := lt_min_iff.mp h2.2
    have hz : z ∈ joinBox :=
      ⟨(abs_of_nonneg h1.1).trans_lt h1b, (abs_of_nonneg h2.1).trans_lt h2b⟩
    rw [SignedCalibration.pullFamily, SignedCalibration.pullField, overlay_out _ _ (pace.exceptional he hz)]
    exact pack.exceptional D he ⟨h1.1,h1r⟩ ⟨h2.1,h2r⟩

end Yamabe.Surgery.ArcTorus.Restoration

namespace Yamabe.Surgery.ArcTorus.Restoration

open Filter

/-! ## Conclusion -/

public theorem exists_restored_calibration :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ η : ℝ, 0 < η →
    ∃ S : ℝ, 100 ≤ S ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ radius : ℝ, 0 < radius ∧
      ∀ᶠ R in atTop, ∃ w, BlockGeometry.UniformBounds B C η S R radius w ∧ PostBand S R w := by
  obtain ⟨K, _, hk⟩ := exists_pace
  obtain ⟨B, hb, h⟩ := BlockGeometry.exists_pack
  refine ⟨max B K, hb.trans (le_max_left _ _), fun η hη => ?_⟩
  obtain ⟨S, hs, hslow⟩ := hk η hη
  obtain ⟨C, hc, r, hr, hm⟩ := h η hη S hs
  refine ⟨S, hs, max C (restorationBound K), hc.trans (le_max_left _ _), min r Klein.width,
    lt_min hr (by norm_num [Klein.width]), ?_⟩
  filter_upwards [hslow, hm] with R pace raw
  obtain ⟨w, pack, band⟩ := raw
  exact ⟨_, pace.transfer hb pack band, pace.post band⟩

end Yamabe.Surgery.ArcTorus.Restoration

end

end OAI

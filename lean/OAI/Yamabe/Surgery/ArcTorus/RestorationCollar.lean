module

public import OAI.Yamabe.Surgery.ArcTorus.RestorationCalculus
public import OAI.Yamabe.Surgery.BlockPoint.Topology
public import OAI.Yamabe.Surgery.BlockPointAreaProduct
public import OAI.Yamabe.Surgery.ArcTorus.RestorationInterval
public import OAI.Yamabe.Surgery.CalibrationAlmostKahlerData
public import OAI.Yamabe.Surgery.CalibrationFamilies
public import OAI.Yamabe.Surgery.ToricCorner.FormsFrame
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceConvertedData
public import OAI.Yamabe.Surgery.CoframePair
import OAI.Yamabe.Surgery.ToricCorner.FormsCalibrationRegularity
import OAI.Yamabe.Surgery.ToricCorner.FormsCalibrationBounds
import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCalibration
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
# The restoration collar and where to put it

To change the pinched curve in the transverse surface, we only need to enlarge
the two original joined cuffs (and go back). Their collars are
brought **exactly** to hyperbolic, not just on small half collars
but to match the whole geodesic pants model off the other cuffs.
The use of variable weight frees up the radial profile, so we
can use area coordinates and potential independent of shape.
We take a long traverse, so mixed torsion is uniformly tiny,
rather than track a sharp coefficient or its depth distribution.
-/

public section
noncomputable section
namespace Yamabe.Surgery.ArcTorus.Restoration

open Set Filter Topology

/-!
## Charts where we restore the cuffs

There are two joined cuffs (`JoinId`). Each has a chart on each side,
obtained by taking a sector and ordering the coordinates X first.
The charts are disjoint, and glue via a simple reflection at the seam.
-/

@[expose] section

open BlockPoint

abbrev JoinId := { j : Fin 3 // j ≠ 0 }

def joinSector : Bool → JoinId → Sector
  | false, j => ⟨⟨false, j.1⟩, 0⟩
  | true,  j => ⟨⟨true, 0⟩, j.1⟩

def joinSeam (j : JoinId) : Seam := (joinSector false j).edge

def reorder : Bool → CornerCoord → CornerCoord
  | false => Prod.swap
  | true => id

def reflJoin (z : CornerCoord) : CornerCoord :=
  (z.1, (-z.2.1, -z.2.2))

def joinMap (b : Bool) (j : JoinId) : CornerCoord → BlockPoint :=
  sectorMap (joinSector b j) ∘ reorder b

/-! ### Discrete data -/

theorem next_joinSector : ∀ j, (joinSector false j).next = joinSector true j := by decide

private theorem dst_joinSeam (j) : (joinSeam j).dst = (joinSector true j).second :=
  congrArg Sector.second (next_joinSector j)

theorem sign_joinSeam : ∀ j, (joinSeam j).sign = 1 := by decide

private theorem fan_joinSector : ∀ b j, (joinSector b j).fan ≠ 4 := by decide

private theorem joinSector_injective : ∀ {b j b' j'},
    joinSector b j = joinSector b' j' → b = b' ∧ j = j' := by decide

theorem turn_joinSector (j z) :
    (joinSector false j).turn (reorder false z) = reflJoin z := by
  have hs := sign_joinSeam j
  have ht : ∀ j, (joinSeam j).twist (joinSector false j).cuff = 0 := by decide
  have hm : (joinSeam j).shift (joinSector false j).cuff = 0 := by
    unfold Seam.shift
    exact ite_eq_right (by simp [Seam.shifted, joinSeam, joinSector])
  unfold joinSeam at hs ht hm
  simp [Sector.turn, hs, ht, hm, reorder, reflJoin]

/-! ### Chart operations -/

theorem continuous_reorder (b) : Continuous (reorder b) := by
  cases b
  · exact continuous_swap
  · exact continuous_id

private theorem reorder_involutive (b) : Function.Involutive (reorder b) := by
  intro; cases b <;> rfl

theorem reflJoin_reflJoin (z) : reflJoin (reflJoin z) = z := by
  simp [reflJoin]

theorem continuous_reflJoin : Continuous reflJoin := by
  unfold reflJoin; fun_prop

abbrev joinBox : Set CornerCoord := CornerCoord.box Klein.width

theorem reorder_box (b) {z} (hz : z ∈ joinBox) : reorder b z ∈ joinBox := by
  cases b
  · exact ⟨hz.2, hz.1⟩
  · exact hz

theorem block_joinMap (b j z) : (joinMap b j z).block = b := by
  cases b <;> rfl

section

variable {b : Bool} {j : JoinId} {z : CornerCoord}

theorem joinMap_injective {b' j' z'}
    (hz : z ∈ joinBox) (hz' : z' ∈ joinBox)
    (h : joinMap b j z = joinMap b' j' z') :
    b = b' ∧ j = j' ∧ z = z' := by
  obtain ⟨hs, hr⟩ := (sectorMap_injective _ _ (reorder_box _ hz) (reorder_box _ hz')).mp h
  obtain ⟨rfl, rfl⟩ := joinSector_injective hs
  exact ⟨rfl, rfl, (reorder_involutive b).injective hr⟩

theorem joinMap_core (hz : z ∈ joinBox)
    (h : joinMap b j z ∈ core) : 0 ≤ z.2.1 := by
  have hq := (sectorMap_mem_core _ (reorder_box b hz)).mp h
  cases b
  · exact hq.1
  · exact hq.2

theorem joinMap_firstFace {e} (hz : z ∈ joinBox) (hx : 0 < z.1.1) :
    joinMap b j z ∈ firstFace e ↔ b = false ∧ e = joinSeam j ∧ z.2.1 = 0 := by
  refine (sectorMap_mem_firstFace _ _ (reorder_box b hz)).trans ?_
  cases b
  · exact ⟨fun h => ⟨rfl, h.1.symm, h.2.1⟩, fun h => ⟨h.2.1.symm, h.2.2, hx.le⟩⟩
  · simp [reorder, hx.ne']

theorem joinMap_secondFace {e : Seam} (hz : z ∈ joinBox) (hx : 0 < z.1.1)
    (h : joinMap b j z ∈ secondFace e.dst) :
    b = true ∧ e = joinSeam j ∧ z.2.1 = 0 := by
  have k := (sectorMap_mem_secondFace _ _ (reorder_box b hz)).mp h
  cases b
  · exact False.elim (hx.ne' k.2.1)
  · refine ⟨rfl, ?_, k.2.1⟩
    have he : e.dst = (joinSeam j).dst := k.1.symm.trans (dst_joinSeam j).symm
    simpa only [Seam.source_dst] using congrArg Seam.source he

private theorem continuousAt_joinMap (b j) (hz : z ∈ joinBox) :
    ContinuousAt (joinMap b j) z := by
  refine ContinuousAt.comp (g := sectorMap _) ?_ (continuous_reorder b).continuousAt
  have hr := reorder_box b hz
  exact (continuous_mk _).continuousAt.comp <|
    ((Pants.continuousAt_cuff _ hr.1).comp continuousAt_fst).prodMk
      ((Pants.continuousAt_cuff _ hr.2).comp continuousAt_snd)

end
/-! ### Scale assumptions -/

structure ScaleBounds (S R : ℝ) : Prop where
  pos : 0 < S
  large : logCutoff + 1 ≤ R
  tiny : ToricCorner.thin R (0.125 * S) < 1 / 2000

variable {S R x : ℝ}

private theorem eventually_scaleBounds (hS : 0 < S) : ∀ᶠ R in atTop, ScaleBounds S R := by
  have hp : 0 < 0.125 * S := by positivity
  filter_upwards [eventually_ge_atTop (logCutoff + 1),
    ToricCorner.eventually_thin hp (show 0 < (1:ℝ)/2000 by norm_num)] with _ h h' using ⟨hS, h, h'⟩

theorem active_pos (hx : x ∈ activeInterval S R) : 0 < x :=
  (ToricCorner.thin_pos _ _).trans_le hx.1

namespace ScaleBounds

variable (h : ScaleBounds S R)
include h

private theorem logCutoff_le : logCutoff ≤ R := (le_add_of_nonneg_right zero_le_one).trans h.large

private theorem rpos : 0 < R := logCutoff_pos.trans_le h.logCutoff_le

theorem plateau_active : plateau S R ⊆ activeInterval S R := by
  have hm := (ToricCorner.thin_strictAnti h.rpos).antitone
  exact Icc_subset_Icc (hm (by linarith [h.pos])) (hm (by linarith [h.pos]))

theorem active_small (hx : x ∈ activeInterval S R) : |x| < 1 / 2000 := by
  rw [abs_of_pos (active_pos hx)]
  exact hx.2.trans_lt h.tiny

private theorem active_width (hx : x ∈ activeInterval S R) : |x| < Klein.width :=
  (h.active_small hx).trans (by norm_num [Klein.width])

theorem past_ramp (hx : x ∈ activeInterval S R) :
    ToricCorner.thin R (0.55 * S) < x :=
  (ToricCorner.thin_strictAnti h.rpos (show 0.45 * S < 0.55 * S by linarith [h.pos])).trans_le hx.1

private theorem upper {d : ℝ} (hx : ToricCorner.thin R (d * S) ≤ x) : fraction S R x ≤ d := by
  have hl := Real.log_le_log (ToricCorner.thin_pos _ _) hx
  rw [ToricCorner.thin, Real.log_exp] at hl
  rw [fraction, div_le_iff₀ (mul_pos h.pos h.rpos)]
  linarith

private theorem lower {d : ℝ} (hx : 0 < x) (hl : x ≤ ToricCorner.thin R (d * S)) :
    d ≤ fraction S R x := by
  have hlog := Real.log_le_log hx hl
  rw [ToricCorner.thin, Real.log_exp] at hlog
  rw [fraction, le_div_iff₀ (mul_pos h.pos h.rpos)]
  linarith

private theorem plateau_shape (hx : x ∈ plateau S R) :
    ∀ᶠ y in 𝓝 x, shape S R y = logCutoff :=
  have hp := active_pos (h.plateau_active hx)
  shape_full hp (h.lower hp hx.2) (h.upper hx.1)

private theorem shape_outside (hx : 0 < x) (hx' : x ∉ activeInterval S R) :
    ∀ᶠ y in 𝓝 x, shape S R y = R := by
  apply shape_rest hx
  rcases le_total x (ToricCorner.thin R (0.45 * S)) with hlo|hlo
  · exact .inr (h.lower hx hlo)
  exact .inl (h.upper (le_of_not_ge (fun hhi => hx' ⟨hlo,hhi⟩)))

end ScaleBounds

/-! ### Support

Work with a closed zone in the `joinBox`, so off-support there is
no change as a germ. It extends across the boundary face.
-/

def zone (S R : ℝ) : Set CornerCoord :=
  {z | z.1.1 ∈ activeInterval S R ∧ |z.2.1| ≤ 1 / 32}

def touched (S R : ℝ) : Set BlockPoint :=
  {y | ∃ b j z, z ∈ zone S R ∧ joinMap b j z = y}

theorem zone_reflect {z} (hz : z ∈ zone S R) : reflJoin z ∈ zone S R := by
  refine ⟨hz.1, ?_⟩
  simpa only [reflJoin, abs_neg] using hz.2

theorem zone_touched (b j) {z} (hz : z ∈ zone S R) : joinMap b j z ∈ touched S R :=
  ⟨b, j, z, hz, rfl⟩

private theorem zone_compact : IsCompact (zone S R) := by
  have eq : zone S R =
      (activeInterval S R ×ˢ univ) ×ˢ (Icc (-(1/32)) (1/32) ×ˢ univ) := by
    ext z
    simp [zone, abs_le]
  rw [eq]
  exact (isCompact_Icc.prod isCompact_univ).prod (isCompact_Icc.prod isCompact_univ)

namespace ScaleBounds

variable (h : ScaleBounds S R)
include h

theorem box {z} (hz : z ∈ zone S R) : z ∈ joinBox :=
  ⟨h.active_width hz.1, hz.2.trans_lt (by norm_num [Klein.width])⟩

theorem closed : IsClosed (touched S R) := by
  have eq : touched S R = ⋃ b, ⋃ j, joinMap b j '' zone S R := by
    ext
    simp only [touched, mem_ofPred_eq, mem_iUnion, mem_image]
  rw [eq]
  refine isClosed_iUnion_of_finite fun b => isClosed_iUnion_of_finite fun j => ?_
  exact (zone_compact.image_of_continuousOn fun _ hz =>
    (continuousAt_joinMap b j (h.box hz)).continuousWithinAt).isClosed

theorem outside {b j z} (hz : z ∈ joinBox) (ho : z ∉ zone S R) :
    joinMap b j z ∉ touched S R := by
  rintro ⟨b', j', z', hz', he⟩
  obtain rfl := (joinMap_injective (h.box hz') hz he).2.2
  exact ho hz'

theorem exceptional {s : Sector} {z} (he : s.fan = 4) (hz : z ∈ joinBox) :
    sectorMap s z ∉ touched S R := by
  rintro ⟨b, j, z', hz', hmap⟩
  obtain rfl := ((sectorMap_injective _ _ (reorder_box b (h.box hz')) hz).mp hmap).1
  exact fan_joinSector b j he

end ScaleBounds

end

open ProductGeometry ToricCorner
open scoped Matrix ContDiff

/-!
## Restoration collar

Apply the varying profiles to the signed calibration in join coordinates.
Here we verify the inequalities (torsion and metric), and
the regularity and symmetry across the join.
-/

section

def crossU (S R : ℝ) : Profile₂ :=
  Blend.mix (hyperU Klein.C) Converted.U ∘ shape S R

def crossV (S R : ℝ) : Profile₂ :=
  Blend.mix (hyperV Klein.C) Converted.V ∘ shape S R

private def interpolatedMetric (S R : ℝ) : Vec → MetricCoefficients :=
  mixed (crossU S R) (crossV S R)

/-- Recipe independent of clamp threshold. -/
def collar (S R : ℝ) (z : CornerCoord) : SignedCalibration CornerTangent :=
  signedCalibration (interpolatedMetric S R) (ToricCorner.momentum z)

/-- Slow enough motion in the space of profiles. -/
structure MotionBound (K η S R : ℝ) : Prop extends ScaleBounds S R where
  ge : 1 ≤ K
  tinyMotion : ∀ {p : Vec}, 0 < p 0 → |p 1| ≤ 1 → ∃ v : ℝ,
    ProfileBounds (crossU S R) (crossV S R) (p 0) (p 1) K v ∧
    p 0 * v ≤ min 1 η / 20000

variable {K η S R : ℝ}

/-- The order of choices: first the constant K (controls weight, metric),
then choose S huge to meet the error budget η. -/
private theorem exists_pace_of
    (fixed : Blend.Fixed (hyperU Klein.C) (hyperV Klein.C))
    (pinch : Blend.UniformProfileBounds Converted.U Converted.V) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ η : ℝ, 0 < η →
      ∃ S : ℝ, 100 ≤ S ∧ ∀ᶠ R in atTop, MotionBound K η S R := by
  obtain ⟨K, hK, tame⟩ := Blend.uniform fixed pinch
  obtain ⟨c, _, speed⟩ := shape_speed
  refine ⟨K, hK, fun η hη => ?_⟩
  let v := min 1 η / 20000
  have hv : 0 < v := by unfold v; positivity
  let S := max 100 (K * c / v)
  have hs : 100 ≤ S := le_max_left _ _
  have hs' : 0 < S := (by norm_num : (0:ℝ) < 100).trans_le hs
  refine ⟨S, hs, ?_⟩
  filter_upwards [eventually_scaleBounds hs'] with R room
  refine ⟨room, hK, ?_⟩
  intro p hx hp
  have h := tame _ (logCutoff_le_shape S room.logCutoff_le (p 0)) _ hp
  refine ⟨_, h.reparam (shape_smooth S R hx), ?_⟩
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (speed hs' room.logCutoff_le hx)
    (zero_le_one.trans hK)).trans ?_
  change K * (c / S) ≤ v
  rw [← mul_div_assoc, div_le_iff₀ hs', mul_comm v, ← div_le_iff₀ hv]
  exact le_max_right _ _

namespace MotionBound

variable (pace : MotionBound K η S R)
include pace

private theorem local_ok {p : Vec} (hx : 0 < p 0) (hp : |p 1| ≤ 1) :
    ContDiffAt ℝ ∞ (interpolatedMetric S R) p ∧ (interpolatedMetric S R p).IsPositive := by
  obtain ⟨_, h, _⟩ := pace.tinyMotion hx hp
  exact ⟨mixed.smooth hx h, mixed.good hx h⟩

/-! ### Symmetry -/

theorem reflected
    {z : CornerCoord} (hx : 0 < z.1.1) (hp : |z.2.1| ≤ 1)
    (L : CornerTangent →L[ℝ] CornerTangent) (hL : ∀ v, L v = (v.1, -v.2)) :
    (collar S R (reflJoin z)).pull L = collar S R z := by
  have hu (x p) : crossU S R x (-p) = crossU S R x p :=
    Blend.mix_even (hyperU_neg _ _) (Converted.U_neg _ _)
  have hv (x p) : crossV S R x (-p) = crossV S R x p :=
    Blend.mix_even (hyperV_neg _ _) (Converted.V_neg _ _)
  have hm : mixed.mirror *ᵥ ToricCorner.momentum z = momentum (reflJoin z) := mixed.mirror_vec _
  have hx' : 0 < (mixed.mirror *ᵥ ToricCorner.momentum z) 0 := by rw [hm]; exact hx
  have hp' : |(mixed.mirror *ᵥ ToricCorner.momentum z) 1| ≤ 1 := by rw [hm]; exact (abs_neg _).trans_le hp
  obtain ⟨hs, hg⟩ := pace.local_ok hx' hp'
  rw [collar, collar, ← hm]
  rw [← signedCalibration_pull (by rw [mixed.mirror_det]; norm_num)
    (hs.differentiableAt (by simp)) hg]
  · rw [interpolatedMetric, mixed.mirror_pull hu hv]
  · intro v; rw [hL, mixed.mirror_vec]; rfl
  · intro v
    rw [hL, mixed.mirror_transpose, mixed.mirror_vec]
    change ![v.1.2, - -v.2.2] = _
    rw [neg_neg]
    rfl

/-! ### On the zone -/

variable {z : CornerCoord}

omit pace in
private theorem momentum (hz : z ∈ zone S R) :
    0 < ToricCorner.momentum z 0 ∧ |ToricCorner.momentum z 1| < 1 :=
  ⟨active_pos hz.1, hz.2.trans_lt (by norm_num)⟩

theorem regular (hz : z ∈ zone S R) (D : ℝ) :
    SignedCalibration.RegularAt (fun _ : ℝ => collar S R) D z := by
  obtain ⟨hx, hp⟩ := momentum hz
  have h : ∀ᶠ t in 𝓝 (D, ToricCorner.momentum z),
      ContDiffAt ℝ ∞ (interpolatedMetric S R) t.2 ∧ (interpolatedMetric S R t.2).IsPositive := by
    have h₁ : Continuous (fun t : ℝ × Vec => t.2 0) := by fun_prop
    have h₂ : Continuous (fun t : ℝ × Vec => |t.2 1|) := by fun_prop
    filter_upwards [h₁.continuousAt.eventually (eventually_gt_nhds hx),
      h₂.continuousAt.eventually (eventually_lt_nhds hp)] with _ hx' hp'
    exact pace.local_ok hx' hp'.le
  exact ⟨_, _, _, signedCalibration_shows (f := fun _ => interpolatedMetric S R)
    (h.mono fun t ht => ht.1.comp (f := Prod.snd) t contDiffAt_snd)
    (h.mono fun _ ht => ht.2)⟩

theorem area (hz : z ∈ zone S R) :
    (collar S R z).area = productArea Cyl.area Cyl.area :=
  signedCalibration_area (pace.local_ok (momentum hz).1 (momentum hz).2.le).2

theorem bound (hz : z ∈ zone S R) :
    (collar S R z).Bound K (10000 * (K + 1)) ∧ (collar S R z).torsion.norm ≤ η := by
  obtain ⟨hx, hp⟩ := momentum hz
  obtain ⟨v, h, ht⟩ := pace.tinyMotion hx hp.le
  have hg := mixed.good hx h
  have p := mixed.p_le hx h
  have q := mixed.q_le hx h
  have g := mixed.grad_le hx h
  rw [collar, interpolatedMetric]
  have hlo : (signedCalibration (mixed (crossU S R) (crossV S R)) (ToricCorner.momentum z)).torsion.norm ≤ min 1 η :=
    (signedCalibration_tau_norm hg).trans (by linarith only [p, q, ht])
  have h1 := min_le_left 1 η
  refine ⟨⟨?_, ?_, hlo.trans (h1.trans pace.ge), ?_⟩, hlo.trans (min_le_right _ _)⟩
  · rw [signedCalibration_q, mixed.weight hx h]
    refine ⟨?_, h.weight⟩
    exact inv_le_of_inv_le₀
      (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr h.pos)) h.weightInv
  · exact (signedCalibration_tau_bare hg).trans (by linarith only [p, q, g, ht, h1])
  · exact (signedCalibration_tau_p hg).trans (by linarith only [p, ht, h1])

/-! ### Axis costs -/

omit pace in
private theorem axis {p a b : ℝ} (hp : |p| ≤ 1)
    (ha : p^2 * a ≤ K) (hb : b ≤ K) (hk : 0 ≤ K)
    (v : ℝ × ℝ) :
    p^2 * (a * v.1^2 + b * v.2^2) ≤ (2*K) * ‖v‖^2 := by
  have hb' : p^2 * b ≤ K :=
    (mul_le_mul_of_nonneg_left hb (sq_nonneg p)).trans
      (mul_le_of_le_one_left hk ((sq_le_one_iff_abs_le_one _).mpr hp))
  have h1 : v.1^2 ≤ ‖v‖^2 := by
    rw [← sq_abs v.1]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
  have h2 : v.2^2 ≤ ‖v‖^2 := by
    rw [← sq_abs v.2]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  rw [mul_add, ← mul_assoc, ← mul_assoc (p^2) b, two_mul, add_mul]
  exact add_le_add (mul_le_mul ha h1 (sq_nonneg _) hk) (mul_le_mul hb' h2 (sq_nonneg _) hk)

theorem axis_fst (hz : z ∈ zone S R) (v : ℝ × ℝ) :
    z.1.1^2 * (collar S R z).metric (v,0) (v,0) ≤ (2*K) * ‖v‖^2 := by
  obtain ⟨hx, hp⟩ := momentum hz
  obtain ⟨_, h, _⟩ := pace.tinyMotion hx hp.le
  rw [collar, interpolatedMetric, signedCalibration_g_fst (mixed.good hx h), mixed.inverse hx h, mixed.matrix]
  have hx1 : |ToricCorner.momentum z 0| ≤ 1 := (pace.active_small hz.1).le.trans (by norm_num)
  have ha : (ToricCorner.momentum z 0)^2 * ((ToricCorner.momentum z 0)^2)⁻¹ ≤ K :=
    (mul_inv_cancel₀ (pow_ne_zero _ hx.ne')).trans_le pace.ge
  exact axis hx1 ha (((sq_le_one_iff_abs_le_one _).mpr hx1).trans pace.ge)
    (zero_le_one.trans pace.ge) _

theorem axis_snd (hz : z ∈ zone S R) (v : ℝ × ℝ) :
    z.2.1^2 * (collar S R z).metric (0,v) (0,v) ≤ (2*K) * ‖v‖^2 := by
  obtain ⟨hx, hp⟩ := momentum hz
  obtain ⟨_, h, _⟩ := pace.tinyMotion hx hp.le
  rw [collar, interpolatedMetric, signedCalibration_g_snd (mixed.good hx h), mixed.inverse hx h, mixed.matrix]
  exact axis hp.le h.radial h.angle (zero_le_one.trans pace.ge) _

end MotionBound

end

/-!
## Matching at the ends

Weaving from toric data depends on derivatives.
Plateau and off-support formulas therefore use agreement
of actual germs of the profiles, not just pointwise values.
-/

section

@[expose] def baseline (R : ℝ) (z : CornerCoord) : SignedCalibration CornerTangent :=
  SurfaceCalibration.prod (cusp z.1.1) (converted (thin R 1) z.2.1)

private def diagon (U V : ℝ → ℝ) (p : Vec) : MetricCoefficients :=
  MetricCoefficients.pack !![hyperU 0 (p 0), 0; 0, U (p 1)] (hyperV 0 (p 0) + V (p 1))

variable {S R : ℝ}

private theorem eq_diagon {U V : ℝ → ℝ} {p : Vec}
    (hu : crossU S R (p 0) (p 1) = U (p 1))
    (hv : crossV S R (p 0) (p 1) = V (p 1)) :
    interpolatedMetric S R p = diagon U V p := by
  rw [interpolatedMetric, mixed, diagon, hyperU_zero, hyperV_zero, hu, hv]

private theorem size_bound {d} (hd : logCutoff ≤ d) : Blend.size d ≤ convertWidth :=
  (Blend.size_le hd).trans (by norm_num [convertWidth])

private theorem thin_size : thin R 1 = Blend.size R := by simp [thin, Blend.size]

private theorem same_outer {s p : ℝ} (hs : s ≤ convertWidth)
    (hp : 2*convertWidth ≤ |p|) :
    Converted.U s p = hyperU Klein.C p ∧ Converted.V s p = hyperV Klein.C p :=
  ⟨Converted.U_hyper hs hp, Converted.V_hyper hs hp⟩

private theorem germ_off (room : ScaleBounds S R) {z : CornerCoord}
    (hx : 0 < z.1.1) (hz : z ∉ zone S R) :
    interpolatedMetric S R =ᶠ[𝓝 (ToricCorner.momentum z)]
      diagon (Converted.U (thin R 1)) (Converted.V (thin R 1)) := by
  rw [thin_size]
  have eval : Tendsto (fun p : Vec => p 0) (𝓝 (ToricCorner.momentum z)) (𝓝 z.1.1) :=
    (continuous_apply _).continuousAt
  by_cases h : z.1.1 ∈ activeInterval S R
  · -- Far out on the join cuff; both profiles are hyperbolic.
    have lt : 1 / 32 < |z.2.1| := lt_of_not_ge (fun hh => hz ⟨h, hh⟩)
    have eval' : Tendsto (fun p : Vec => |p 1|) (𝓝 (ToricCorner.momentum z)) (𝓝 |z.2.1|) :=
      (continuous_apply _).abs.continuousAt
    filter_upwards [eval'.eventually (eventually_gt_nhds lt)] with p hp'
    have hfar : 2*convertWidth ≤ |p 1| :=
      (show 2*convertWidth ≤ 1 / 32 by norm_num [convertWidth]).trans hp'.le
    have old := same_outer (size_bound room.logCutoff_le) hfar
    have now := same_outer (size_bound (logCutoff_le_shape S room.logCutoff_le (p 0))) hfar
    exact eq_diagon ((Blend.mix_agree now.1).trans old.1.symm)
      ((Blend.mix_agree now.2).trans old.2.symm)
  · -- Outside X program.
    filter_upwards [eval.eventually (room.shape_outside hx h)] with p hd
    change shape S R (p 0) = R at hd
    refine eq_diagon ?_ ?_
    · rw [crossU, Function.comp_apply, hd, Blend.mix_thin _ _ room.large]
    · rw [crossV, Function.comp_apply, hd, Blend.mix_thin _ _ room.large]

private theorem germ_plateau (room : ScaleBounds S R) {z : CornerCoord}
    (hx : z.1.1 ∈ plateau S R) :
    interpolatedMetric S R =ᶠ[𝓝 (ToricCorner.momentum z)] diagon (hyperU Klein.C) (hyperV Klein.C) := by
  have eval : Tendsto (fun p : Vec => p 0) (𝓝 (ToricCorner.momentum z)) (𝓝 z.1.1) :=
    (continuous_apply _).continuousAt
  filter_upwards [eval.eventually (room.plateau_shape hx)] with p hd
  change shape S R (p 0) = logCutoff at hd
  refine eq_diagon ?_ ?_
  · rw [crossU, Function.comp_apply, hd, Blend.mix_logCutoff]
  · rw [crossV, Function.comp_apply, hd, Blend.mix_logCutoff]

private theorem collar_diagon {z : CornerCoord} (hx : 0 < z.1.1)
    {U V : ℝ → ℝ} (ok : Profile.Valid U V z.2.1)
    (germ : interpolatedMetric S R =ᶠ[𝓝 (ToricCorner.momentum z)] diagon U V) :
    collar S R z = SurfaceCalibration.prod (cusp z.1.1) (profile U V z.2.1) := by
  have hp : 0 < z.1.1^2 + (0:ℝ)^2 := by positivity
  rw [cusp, ← profile_hyper hp]
  exact weave_profile (p := ToricCorner.momentum z) (hyper_ok hp) ok germ

private theorem hyper_pos (p : ℝ) : 0 < p^2 + Klein.C^2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos Klein.C_pos _)

theorem ScaleBounds.collar_off (room : ScaleBounds S R) {z : CornerCoord}
    (hx : 0 < z.1.1) (hz : z ∉ zone S R) :
    collar S R z = baseline R z := by
  have hs : thin R 1 ≤ convertWidth := thin_size.trans_le (size_bound room.logCutoff_le)
  exact collar_diagon hx (converted_ok hs (.inl (thin_pos _ _))) (germ_off room hx hz)

theorem ScaleBounds.collar_plateau (room : ScaleBounds S R) {z : CornerCoord}
    (hx : z.1.1 ∈ plateau S R) :
    collar S R z = SurfaceCalibration.prod (cusp z.1.1) (hyper Klein.C z.2.1) := by
  rw [← profile_hyper (hyper_pos z.2.1)]
  exact collar_diagon (active_pos (room.plateau_active hx))
    (hyper_ok (hyper_pos _)) (germ_plateau room hx)

/-! ### Feed in scalar inputs for existence of slow collars -/

theorem exists_pace :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ η : ℝ, 0 < η →
      ∃ S : ℝ, 100 ≤ S ∧ ∀ᶠ R in atTop, MotionBound K η S R := by
  apply exists_pace_of
  · have h (p) := hyper_ok (hyper_pos p)
    exact ⟨contDiff_iff_contDiffAt.mpr fun p => (h p).saU.contDiffAt,
      contDiff_iff_contDiffAt.mpr fun p => (h p).saV.contDiffAt,
      fun p => (h p).pos, fun p => (h p).deriv.self_of_nhds.deriv⟩
  · obtain ⟨K, hk, h⟩ := converted_bounds
    have hk' := zero_lt_one.trans_le hk
    refine ⟨K, hk, ?_⟩
    intro s hs hs' p hp
    have hb : s ≤ convertWidth := hs'.trans (by norm_num [convertWidth])
    obtain ⟨hu, hr, hlo, hhi, hsu, hsv, hl⟩ := h s p hs.le hb (.inl hs) hp
    have ok := converted_ok (p := p) hb (.inl hs)
    refine ⟨(Converted.smoothAt_U (.inl hs)).contDiffAt, (Converted.smoothAt_V (.inl hs)).contDiffAt,
      ok.pos, ok.deriv.self_of_nhds.deriv, hr, ?_, hhi, ?_, ?_, ?_, ?_⟩
    · exact (inv_anti₀ (inv_pos.mpr hk') hu).trans_eq (inv_inv K)
    · exact (inv_anti₀ (inv_pos.mpr hk') hlo).trans_eq (inv_inv K)
    · exact (div_le_iff₀ (Real.sqrt_pos.mpr ok.pos)).mpr hl
    · rw [mul_div_assoc, abs_mul, abs_of_pos hs] at hsu
      exact (le_div_iff₀' hs).mpr hsu
    · rw [abs_mul, abs_of_pos hs] at hsv
      exact (le_div_iff₀' hs).mpr hsv

end

end Yamabe.Surgery.ArcTorus.Restoration

end

end

end OAI

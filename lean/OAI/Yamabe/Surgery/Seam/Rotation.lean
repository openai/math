module

public import OAI.Yamabe.Surgery.Seam.RotationData
public import OAI.Yamabe.Surgery.Pants.SurfaceModel
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
import OAI.Yamabe.Surgery.Pants.Collar
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
# Rotation and shear

For the construction of seam identifications, we need affine circle shears
on the source pants and rotations of the target pants. We also fix a certain
signed symmetry identifying source and target transverse pants. See
`OAI.Yamabe.Surgery.Seam.RotationData`. Here are the results about these auxiliary maps.

* Rotation profile `rotAdd` has smooth potential `rotPhase` supported
  away from the ends.
* `alpha` has a real lift on the entire front side, compatible with the
  chosen cuff angles. Its explicit construction was on the two panels;
  here we check the matching at both overlaps of each cuff, using the
  zero sum of twists and hyperbolic reflection formulas.
* The combined rotation-after-symmetry on a very thin collar is just
  angle multiplication by sign.
* The symmetry (isometry) and rotation are smooth with smooth inverses
  and preserve `bdry`.
-/

public section
namespace Yamabe.Surgery.Seam

open Klein Pants Alpha Filter Topology
open scoped ContDiff

local notation "A" => AddCircle (1 : ℝ)
local notation "B" => ℝ × ℝ

variable (e : Seam)

/-! ## Signs and rotation profile -/

section

theorem sign_cast : (e.sign : ℝ) = (if e.flip then -sg e.perm else sg e.perm) := by
  have h : e.sign = (if e.flip then -1 else 1) *
      (if e.perm 1 = e.perm 0 + 1 then 1 else -1) := by decide +revert
  rw [h]
  simp only [sg, Int.cast_mul, apply_ite Int.cast, Int.cast_neg, Int.cast_one]
  split_ifs <;> simp

theorem sign_shift (i : Fin 3) : -(e.sign : ℝ) * e.shift i = e.shift i := by
  have h : shifted e i = true → e.sign = -1 := by decide +revert
  unfold shift
  split
  · rw [h (by assumption)]
    norm_num
  · simp

private theorem K_smooth : ContDiff ℝ ∞ rotK := by
  unfold rotK
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private theorem K_lo {p : ℝ} (hp : p ≤ rotLo) : rotK =ᶠ[𝓝 p] id := by
  have : p < 5 / 8000 := lt_of_le_of_lt hp (by norm_num [rotLo])
  filter_upwards [eventually_lt_nhds this] with q hq
  rw [rotK, Real.smoothTransition.one_of_one_le (by linarith), mul_one, id_eq]

private theorem K_hi {p : ℝ} (hp : rotHi ≤ p) : rotK =ᶠ[𝓝 p] (fun _ => 0) := by
  have : 7 / 8000 < p := lt_of_lt_of_le (by norm_num [rotHi]) hp
  filter_upwards [eventually_gt_nhds this] with q hq
  rw [rotK, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

variable (j : Fin 3)

theorem contDiff_rotAdd : ContDiff ℝ ∞ (e.rotAdd j) := by
  rw [show e.rotAdd j = fun p => _ from funext (rotAdd_def e j)]
  exact contDiff_const.mul (ContDiff.deriv' (by simpa using K_smooth))

theorem rotAdd_of_lo {p : ℝ} (hp : p ≤ rotLo) : e.rotAdd j p = e.rotFinal j := by
  rw [rotAdd_def, (K_lo hp).deriv_eq, deriv_id, mul_one]

theorem rotAdd_of_hi {p : ℝ} (hp : rotHi ≤ p) : e.rotAdd j p = 0 := by
  rw [rotAdd_def, (K_hi hp).deriv_eq, deriv_const, mul_zero]

theorem contDiff_rotPhase : ContDiff ℝ ∞ (e.rotPhase j) :=
  (contDiff_id.mul (contDiff_rotAdd e j)).sub (contDiff_const.mul K_smooth)

theorem rotPhase_of_lo {p : ℝ} (hp : p ≤ rotLo) : e.rotPhase j p = 0 := by
  rw [rotPhase, rotAdd_of_lo e j hp, (K_lo hp).eq_of_nhds, id_eq, mul_comm, sub_self]

theorem rotPhase_of_hi {p : ℝ} (hp : rotHi ≤ p) : e.rotPhase j p = 0 := by
  rw [rotPhase, rotAdd_of_hi e j hp, (K_hi hp).eq_of_nhds, mul_zero, mul_zero, sub_self]

theorem deriv_rotPhase (p : ℝ) : deriv (e.rotPhase j) p = p * deriv (e.rotAdd j) p := by
  have hk := (K_smooth.differentiable (by simp) p).hasDerivAt
  have ha := ((contDiff_rotAdd e j).differentiable (by simp) p).hasDerivAt
  calc
    _ = (1 * e.rotAdd j p + p * deriv (e.rotAdd j) p) - e.rotFinal j * deriv rotK p :=
      (((hasDerivAt_id p).mul ha).sub (hk.const_mul (e.rotFinal j))).deriv
    _ = _ := by rw [rotAdd_def, one_mul, add_sub_cancel_left]

end

/-! ## Real lift calculations -/

private theorem int_mod_zero (n : ℤ) : ((n : ℝ) : A) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨n, by rw [zsmul_eq_mul, mul_one]⟩

private theorem affineCuff_mod (b : Bool) (i : Fin 3) (t : ℝ) :
    (affineCuff e b i t : A) =
      e.twist i • (cAngle b i t : A) + (e.shift i : A) := by
  unfold affineCuff
  rw [AddCircle.coe_add, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  split
  · rw [int_mod_zero, add_zero]
  · rw [AddCircle.coe_zero, add_zero]

private theorem jump_law : ∀ (e : Seam) (i : Fin 3),
    edgeJump e (i-1) = edgeJump e (i+1) + e.twist i := by decide

private theorem affine_next (i : Fin 3) (t : ℝ) :
    affineCuff e true i (1/2 - t) = affineCuff e false i t + edgeJump e (i+1) := by
  simp [affineCuff, cAngle]

private theorem affine_prev (i : Fin 3) (t : ℝ) :
    affineCuff e true i (-1/2 - t) = affineCuff e false i t + edgeJump e (i-1) := by
  rw [jump_law]
  simp [affineCuff, cAngle]
  ring

private theorem affine_smooth (b : Bool) (i : Fin 3) :
    ContDiff ℝ ∞ (affineCuff e b i) := by
  unfold affineCuff
  cases b <;> simp only [cAngle, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private theorem window_smooth : ContDiff ℝ ∞ windowFn :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

private theorem window_one {p : ℝ} (hp : p < width) : windowFn p = 1 := by
  unfold width at hp
  exact Real.smoothTransition.one_of_one_le (by linarith)

private theorem window_zero {p : ℝ} (hp : 1/4 < p) : windowFn p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem lt_quarter {p : ℝ} (hp : p < width) : p < 1/4 :=
  lt_trans hp (by norm_num [width])

private theorem liftPanel_smooth (b : Bool) {x : B} (hx : x ∈ D) :
    ContDiffAt ℝ ∞ (liftPanel e b) x := by
  have h : ContDiffAt ℝ ∞ (baseline e b) x := by
    unfold baseline
    cases b
    · exact contDiffAt_const
    · exact ContDiffAt.sum (fun j _ =>
        (window_smooth.contDiffAt.comp x (contDiffAt_toSeam j hx).fst).mul contDiffAt_const)
  exact h.add (ContDiffAt.sum (fun i _ =>
    (window_smooth.contDiffAt.comp x (contDiffAt_toCuff i hx).fst).mul
      (((affine_smooth e b i).contDiffAt.comp x (contDiffAt_toCuff i hx).snd).sub h)))

private theorem baseline_true (j : Fin 3) {x : B} (hx : x ∈ D)
    (hj : (toSeam j x).1 < width) : baseline e true x = edgeJump e j := by
  unfold baseline
  simp only [↓reduceIte]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [window_one hj, one_mul]
  · intro k _ hne
    rw [window_zero ((toSeam_apart' hx (lt_quarter hj)).2 k hne), zero_mul]

/-- In a cuff band our patch lift reads just one prescribed affine function. -/
private theorem liftPanel_eq (b : Bool) (i : Fin 3) {x : B} (hx : x ∈ D)
    (hi : (toCuff i x).1 < width) :
    liftPanel e b x = affineCuff e b i (toCuff i x).2 := by
  unfold liftPanel
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [window_one hi, one_mul, add_sub_cancel]
  · intro k _ hne
    rw [window_zero ((toCuff_apart' hx (lt_quarter hi)).2 k hne), zero_mul]

/-- In the overlap along edge j, the front and rear real lifts differ
by a constant integer (compare using exact reflection formulas). -/
private theorem liftPanel_jump (j : Fin 3) {x y : B}
    (hx : x ∈ D) (hxy : reflect j x = y)
    (hjx : (toSeam j x).1 < width) (hjy : (toSeam j y).1 < width) :
    liftPanel e true y = edgeJump e j + liftPanel e false x := by
  have hy : y ∈ D := hxy ▸ reflect_mem_D j x
  unfold liftPanel
  rw [baseline_true e j hy hjy, show baseline e false x = 0 from rfl, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases (show j = i ∨ j = i+1 ∨ j = i-1 from
    (by decide : ∀ j i : Fin 3, j = i ∨ j = i+1 ∨ j = i-1) j i) with rfl | rfl | rfl
  · -- This cuff does not touch the edge.
    rw [window_zero (toSeam_apart' hy (lt_quarter hjy)).1,
      window_zero (toSeam_apart' hx (lt_quarter hjx)).1, zero_mul, zero_mul]
  · -- Late endpoint of cuff i.
    rw [← fromCuff_toCuff i hx, reflect_fromCuff_next] at hxy
    rw [← hxy, toCuff_fromCuff]
    simp only [affine_next, sub_zero, add_sub_cancel_right]
  · -- ImmersionChart endpoint of cuff i.
    rw [← fromCuff_toCuff i hx, reflect_fromCuff_prev] at hxy
    rw [← hxy, toCuff_fromCuff]
    simp only [affine_prev, sub_zero, add_sub_cancel_right]

private theorem liftPanel_agree (j : Fin 3) {x y : B}
    (hx : x ∈ D) (hxy : reflect j x = y)
    (hjx : (toSeam j x).1 < width) (hjy : (toSeam j y).1 < width) :
    (liftPanel e false x : A) = (liftPanel e true y : A) := by
  rw [liftPanel_jump e j hx hxy hjx hjy, AddCircle.coe_add, int_mod_zero, zero_add]

/-! ## Shear -/

private theorem liftPanel_cross {x y : B} (hx : x ∈ W) (hy : y ∈ W)
    (h : panel false x = panel true y) :
    (liftPanel e false x : A) = (liftPanel e true y : A) := by
  obtain ⟨j,hj,rfl⟩ := panel_overlap (by decide) hx hy h
  apply liftPanel_agree e j (W_subset_D hx) rfl hj
  rw [reflect, toSeam_fromSeam]
  exact neg_lt.mp (hx.2 j)

private theorem liftPanel_glue {x y : B} {b c : Bool}
    (hx : x ∈ W) (hy : y ∈ W) (h : panel b x = panel c y) :
    (liftPanel e b x : A) = (liftPanel e c y : A) := by
  by_cases hbc : b = c
  · subst c
    rw [injOn_panel b hx hy h]
  cases b <;> cases c
  · contradiction
  · exact liftPanel_cross e hx hy h
  · exact (liftPanel_cross e hy hx h.symm).symm
  · contradiction

private theorem alpha_panel (b : Bool) {x : B} (hx : x ∈ W) :
    e.alpha (panel b x) = ↑(liftPanel e b x) := by
  rw [alpha_def]
  exact liftPanel_glue e (half_subset_W (panel b x).coordinate_mem) hx
    (panel_pt (Classical.choose_spec (panel b x).foldHeight_mem))

theorem continuous_alphaLift : Continuous e.alphaLift := by
  rw [show e.alphaLift = liftPanel e false ∘ coordinate from funext (alphaLift_def e)]
  exact continuous_iff_continuousAt.mpr fun z =>
    (liftPanel_smooth e false (W_subset_D (half_subset_W z.coordinate_mem))).continuousAt.comp
      continuous_pt.continuousAt

theorem coe_alphaLift {z : Pants} (hz : z ∈ side false) :
    (e.alphaLift z : A) = e.alpha z := by
  rw [alphaLift_def, ← alpha_panel e false (half_subset_W z.coordinate_mem), panel_pt hz]

private theorem liftPanel_fc (i : Fin 3) (b : Bool) {p t : ℝ} (hp : |p| < width) :
    liftPanel e b (fromCuff i (p,t)) = affineCuff e b i t := by
  rw [liftPanel_eq e b i (fromCuff_mem_D i _) (by rw [toCuff_fromCuff]; exact (abs_lt.mp hp).2), toCuff_fromCuff]

theorem alpha_cuff (i : Fin 3) {x : ℝ × A} (hx : |x.1| < width) :
    e.alpha (Pants.cuff i x) = e.twist i • x.2 + (e.shift i : A) := by
  obtain ⟨p, a⟩ := x
  obtain ⟨b,t,ht,rfl⟩ := exists_cAngle i a
  have hf := half_subset_W (fromCuff_half i p t hx ht)
  rw [cuff_panel i b p t hx hf, alpha_panel e b hf, liftPanel_fc e _ _ hx, affineCuff_mod]

theorem alphaLift_cuff (i : Fin 3) {p θ : ℝ} (hp : |p| < width)
    (hθ : |θ + mark i| ≤ 1/4) :
    e.alphaLift (Pants.cuff i (p,θ)) = e.twist i * θ + e.shift i := by
  let t := θ + mark i
  have hf := fromCuff_half i p t hp hθ
  have he : θ = cAngle false i t := (add_sub_cancel_right ..).symm
  rw [he, cuff_panel i false p t hp (half_subset_W hf), alphaLift_def, pt_panel false hf,
    liftPanel_fc e _ _ hp]
  exact add_zero _

/-! ## Symmetry -/

private theorem iso_angle (i : Fin 3) (θ : ℝ) :
    (cAngle e.flip (e.perm i) (sg e.perm * (θ + mark i)) : A) =
      e.sign • (θ : A) - (e.rotFinal (e.perm i) : A) := by
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_sub, zsmul_eq_mul, rotFinal,
    Equiv.symm_apply_apply, sign_cast, ← sub_eq_zero, ← AddCircle.coe_sub]
  rw [AddCircle.coe_eq_zero_iff]
  unfold cAngle rearShift
  split_ifs
  · exact ⟨1, by rw [one_smul]; ring⟩
  · exact ⟨0, by rw [zero_smul]; ring⟩
  · exact ⟨0, by rw [zero_smul]; ring⟩

theorem iso_cuff (i : Fin 3) {x : ℝ × A} (hx : |x.1| < width) :
    e.iso (Pants.cuff i x) =
      Pants.cuff (e.perm i) (x.1, e.sign • x.2 - (e.rotFinal (e.perm i) : A)) := by
  obtain ⟨p,a⟩ := x
  obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [iso, symm_cuff i _ _ p θ hx, iso_angle]

private theorem boundary_symm (σ : Equiv.Perm (Fin 3)) (b : Bool) (z : Pants) :
    boundary (Pants.symm σ b z) = boundary z := by
  unfold boundary
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i _
    rw [← depth_symm i b z σ]
    exact Finset.inf'_le _ (Finset.mem_univ (σ i))
  · rw [Finset.le_inf'_iff]
    intro j _
    obtain ⟨i,rfl⟩ := σ.surjective j
    rw [depth_symm]
    exact Finset.inf'_le _ (Finset.mem_univ i)

theorem boundary_iso (z : Pants) : boundary (e.iso z) = boundary z :=
  boundary_symm ..

theorem boundary_isoInv (z : Pants) : boundary (e.isoInv z) = boundary z :=
  boundary_symm ..

theorem iso_core (z : Pants) : e.iso z ∈ core ↔ z ∈ core :=
  symm_mem_core ..

theorem isoInv_core (z : Pants) : e.isoInv z ∈ core ↔ z ∈ core :=
  symm_mem_core ..

theorem isoInv_iso (z : Pants) : e.isoInv (e.iso z) = z :=
  symm_left ..

theorem iso_isoInv (z : Pants) : e.iso (e.isoInv z) = z :=
  symm_right ..

/-! ## Rotation -/

section rotateBy
variable (f : Fin 3 → ℝ → ℝ)

private theorem rotateBy_band (j : Fin 3) {z : Pants} (hz : z ∈ band j) :
    rotateBy f z =
      Pants.cuff j ((inverseCollar j z).1, (inverseCollar j z).2 + (f j (inverseCollar j z).1 : A)) := by
  have h : ∃ k, z ∈ band k := ⟨j,hz⟩
  have he : Classical.choose h = j := by
    by_contra hn
    exact Set.disjoint_left.mp (disjoint_band _ _ hn) (Classical.choose_spec h) hz
  rw [rotateBy, dite_eq_left h, he]

private theorem rotateBy_cuff (j : Fin 3) {x : ℝ × A} (hx : |x.1| < width) :
    rotateBy f (Pants.cuff j x) = Pants.cuff j (x.1, x.2 + (f j x.1 : A)) := by
  rw [rotateBy_band f j (cuff_mem_band j hx), inverseCollar_cuff j hx]

private theorem rotateBy_out {z : Pants} (hz : ¬ ∃ j, z ∈ band j) :
    rotateBy f z = z := by rw [rotateBy, dite_eq_right hz]

private theorem rotateBy_self (hf : ∀ j p, rotHi ≤ p → f j p = 0)
    {z : Pants} (hz : rotHi ≤ boundary z) :
    rotateBy f z = z := by
  by_cases h : ∃ j, z ∈ band j
  · obtain ⟨j,hj⟩ := h
    rw [boundary_band j z hj, ← inverseCollar_fst j z hj] at hz
    rw [rotateBy_band f j hj, hf j _ hz, AddCircle.coe_zero, add_zero]
    exact cuff_inverseCollar j z hj
  · exact rotateBy_out f h

private theorem boundary_rotateBy (z : Pants) : boundary (rotateBy f z) = boundary z := by
  by_cases h : ∃ j, z ∈ band j
  · obtain ⟨j,hj⟩ := h
    rw [rotateBy_band f j hj, boundary_band j z hj, boundary_cuff]
    · exact inverseCollar_fst j z hj
    · exact inverseCollar_width j z hj
  · rw [rotateBy_out f h]

private theorem rotateBy_left (z : Pants) : rotateBy (-f) (rotateBy f z) = z := by
  by_cases h : ∃ j, z ∈ band j
  · obtain ⟨j,hj⟩ := h
    rw [rotateBy_band f j hj, rotateBy_cuff]
    · simp only [Pi.neg_apply, AddCircle.coe_neg, add_neg_cancel_right]
      exact cuff_inverseCollar j z hj
    · exact inverseCollar_width j z hj
  · rw [rotateBy_out f h, rotateBy_out _ h]

end rotateBy

theorem rot_cuff (j : Fin 3) {x : ℝ × A} (hx : |x.1| < width) :
    e.rot (Pants.cuff j x) = Pants.cuff j (x.1, x.2 + (e.rotAdd j x.1 : A)) := by
  rw [rot_def, rotateBy_cuff _ _ hx]

theorem rot_eq_self {z : Pants} (hz : rotHi ≤ boundary z) : e.rot z = z := by
  rw [rot_def]
  exact rotateBy_self _ (fun j _ h => rotAdd_of_hi e j h) hz

theorem rotInv_cuff (j : Fin 3) {x : ℝ × A} (hx : |x.1| < width) :
    e.rotInv (Pants.cuff j x) = Pants.cuff j (x.1, x.2 - (e.rotAdd j x.1 : A)) := by
  rw [rotInv_def, rotateBy_cuff _ _ hx, Pi.neg_apply, Pi.neg_apply, AddCircle.coe_neg,
    sub_eq_add_neg]

theorem rotInv_eq_self {z : Pants} (hz : rotHi ≤ boundary z) : e.rotInv z = z := by
  rw [rotInv_def]
  exact rotateBy_self _ (fun j _ h => neg_eq_zero.mpr (rotAdd_of_hi e j h)) hz

theorem boundary_rot (z : Pants) : boundary (e.rot z) = boundary z := by
  rw [rot_def, boundary_rotateBy]

theorem boundary_rotInv (z : Pants) : boundary (e.rotInv z) = boundary z := by
  rw [rotInv_def, boundary_rotateBy]

theorem rot_core (z : Pants) : e.rot z ∈ core ↔ z ∈ core := by
  rw [core_boundary, core_boundary, boundary_rot]

theorem rotInv_core (z : Pants) : e.rotInv z ∈ core ↔ z ∈ core := by
  rw [core_boundary, core_boundary, boundary_rotInv]

theorem rotInv_rot (z : Pants) : e.rotInv (e.rot z) = z := by
  rw [rot_def, rotInv_def, rotateBy_left]

theorem rot_rotInv (z : Pants) : e.rot (e.rotInv z) = z := by
  rw [rot_def, rotInv_def]
  simpa only [neg_neg] using rotateBy_left (-e.rotAdd) z

theorem rot_iso_cuff (i : Fin 3) {x : ℝ × A} (hx : -width < x.1) (hx' : x.1 ≤ rotLo) :
    e.rot (e.iso (Pants.cuff i x)) = Pants.cuff (e.perm i) (x.1, e.sign • x.2) := by
  have hw : |x.1| < width := abs_lt.mpr ⟨hx, hx'.trans_lt (by norm_num [rotLo, width])⟩
  rw [iso_cuff e i hw, rot_cuff]
  · simp only [rotAdd_of_lo e _ hx', sub_add_cancel]
  · exact hw

/-! ## Manifolds smoothness -/

open Manifolds

private theorem smoothAt_check
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [Space X] [Space Y] [Space Z]
    {f : X → Y} {g : Y → Z} {x : X} (hf : LocalDiffeomorphismAt ⊤ f x) (hg : SmoothAt ⊤ (g ∘ f) x) :
    SmoothAt ⊤ g (f x) := by
  obtain ⟨k,_,hk,left,right⟩ := hf
  have hx : k (f x) = x := left.self_of_nhds
  apply (hg.comp_of_eq hk hx).congr_of_eventuallyEq
  filter_upwards [right] with y hy
  exact (congrArg g hy).symm

theorem smooth_alpha : Smooth ⊤ e.alpha := by
  intro z
  obtain ⟨b,x,hhalf,rfl⟩ := exists_panel z
  have hx := half_subset_W hhalf
  apply smoothAt_check (localDiffeomorphismAt_panel b hx)
  have hn := isOpen_W.mem_nhds hx
  have hs : SmoothAt ⊤ (liftPanel e b) x :=
    .of_contDiffOn (fun y hy =>
      (liftPanel_smooth e b (W_subset_D hy)).contDiffWithinAt) hn
  apply (smooth_coe_circle.smoothAt.comp hs).congr_of_eventuallyEq
  filter_upwards [hn] with y hy using alpha_panel e b hy

theorem smooth_iso : Smooth ⊤ e.iso := smooth_symm e.perm e.flip

theorem smooth_isoInv : Smooth ⊤ e.isoInv := smooth_symm e.perm.symm e.flip

theorem invLocalDiffeomorphismAt_iso (z : Pants) : LocalInverseAt ⊤ e.iso e.isoInv z :=
  ⟨smooth_iso e _, smooth_isoInv e _,
    Eventually.of_forall (isoInv_iso e), Eventually.of_forall (iso_isoInv e)⟩

private theorem obtained_cuff {z : Pants} (hz : boundary z ≤ rotHi) :
    ∃ j x, |(x : B).1| < width ∧ z = cuffL j x := by
  have hw : rotHi < width := by norm_num [rotHi, width]
  obtain ⟨j,hj⟩ := boundary_exists_band z (hz.trans_lt hw)
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective (inverseCollar j z).2
  refine ⟨j, ((inverseCollar j z).1, t), inverseCollar_width j z hj, ?_⟩
  rw [cuffL, ht]
  exact (cuff_inverseCollar j z hj).symm

private theorem smooth_rotateBy {f : Fin 3 → ℝ → ℝ}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hzero : ∀ j p, rotHi ≤ p → f j p = 0) :
    Smooth ⊤ (rotateBy f) := by
  intro z
  rcases le_or_gt (boundary z) rotHi with hz|hz
  · obtain ⟨j,x,hx,rfl⟩ := obtained_cuff hz
    apply smoothAt_check (cuffL_localDiffeomorphismAt j hx)
    let g (y : B) := (y.1, y.2 + f j y.1)
    have hg : Smooth ⊤ g :=
      .of_contDiff (contDiff_fst.prodMk (contDiff_snd.add ((hf j).comp contDiff_fst)))
    have hk : SmoothAt ⊤ (cuffL j) (g x) := by
      have : LocalDiffeomorphismAt ⊤ (cuffL j) (g x) := cuffL_localDiffeomorphismAt j hx
      obtain ⟨_,hk⟩ := this
      exact hk.smoothAt
    apply (hk.comp (hg x)).congr_of_eventuallyEq
    have hn : ∀ᶠ y in 𝓝 x, |y.1| < width :=
      continuous_fst.abs.continuousAt.eventually (eventually_lt_nhds hx)
    filter_upwards [hn] with y hy
    simp only [Function.comp_apply, cuffL, g, AddCircle.coe_add]
    exact rotateBy_cuff f j hy
  · apply smoothAt_id.congr_of_eventuallyEq
    filter_upwards [continuous_boundary.continuousAt.eventually (eventually_gt_nhds hz)]
      with w hw using rotateBy_self f hzero hw.le

theorem smooth_rot : Smooth ⊤ e.rot := by
  rw [rot_def]
  exact smooth_rotateBy (contDiff_rotAdd e) (fun j _ => rotAdd_of_hi e j)

theorem smooth_rotInv : Smooth ⊤ e.rotInv := by
  rw [rotInv_def]
  exact smooth_rotateBy (fun j => (contDiff_rotAdd e j).neg)
    (fun j _ hp => neg_eq_zero.mpr (rotAdd_of_hi e j hp))

theorem invLocalDiffeomorphismAt_rot (z : Pants) : LocalInverseAt ⊤ e.rot e.rotInv z :=
  ⟨smooth_rot e _, smooth_rotInv e _,
    Eventually.of_forall (rotInv_rot e), Eventually.of_forall (rot_rotInv e)⟩

end Yamabe.Surgery.Seam

end

end OAI

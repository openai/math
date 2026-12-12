module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Claims
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.MeanValue
import all OAI.NumberTheory.Transcendence.CurvePeriods.Pair.TransferBudgets

-- Reuse the prior private slab volume bound.

/-!
# Chambers and cube models

Uniform boundary neighborhood bound by the prior CurvePeriods sheet estimate
(`Tray.slab_size`); this gives a ball inside a chamber, hence distortion
control. Null walls. Change of variables. Bounded cuts for composition
and inversion. In particular, the open image of the model covers the cube
off the latter cuts, since it has full measure and the new chambers there
are homogeneous for membership in that image.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Cube
open Set MeasureTheory Filter Metric Matrix
open scoped Topology Classical

variable {ι κ : Type}
variable {s t : Finset (Wall ι)} {x y : ι → ℝ}

def half (ι : Type) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ico (0:ℝ) 1}

lemma room_sub : room ι ⊆ half ι := fun _ hx i => Ioo_subset_Ico_self (hx i)
lemma off_half : off s ⊆ half ι := fun _ hx => room_sub hx.1

lemma off_anti (h : s ⊆ t) : off t ⊆ off s :=
  fun _ hx => ⟨hx.1, fun w hw => hx.2 w (h hw)⟩

/-! ### Pieces -/

lemma SamePiece.refl : SamePiece s x x := fun _ _ => .rfl
lemma SamePiece.symm (h : SamePiece s x y) : SamePiece s y x :=
  fun w hw => (h w hw).symm
lemma SamePiece.mono (h : SamePiece t x y) (hs : s ⊆ t) : SamePiece s x y :=
  fun w hw => h w (hs hw)

def panel (s : Finset (Wall ι)) (x : ι → ℝ) : s → Bool :=
  fun w => decide (w.val.form x < w.val.level)

lemma samePiece_iff : SamePiece s x y ↔ panel s x = panel s y := by
  simp [funext_iff, panel, SamePiece]

def chamber (s : Finset (Wall ι)) (x : ι → ℝ) :=
  {y ∈ off s | SamePiece s x y}

lemma chamber_eq : chamber s x =
    room ι ∩ ⋂ w ∈ s, (if w.form x < w.level then {y | w.form y < w.level}
      else {y | w.level < w.form y}) := by
  ext y
  simp only [mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨⟨hy,h⟩,hxy⟩
    refine ⟨hy, fun w hw => ?_⟩
    split
    · exact (hxy w hw).mp ‹_›
    · exact lt_of_le_of_ne (not_lt.mp (mt (hxy w hw).mpr ‹_›)) (h w hw).symm
  · rintro ⟨hy,h⟩
    refine ⟨⟨hy, fun w hw => ?_⟩, fun w hw => ?_⟩ <;> specialize h w hw <;>
      split at h <;> simp only [mem_ofPred_eq] at h
    · exact h.ne
    · exact h.ne'
    · exact iff_of_true ‹_› h
    · exact iff_of_false ‹_› h.not_gt

lemma convex_room : Convex ℝ (room ι) :=
  fun _ hx _ hy _ _ ha hb hab i => convex_Ioo _ _ (hx i) (hy i) ha hb hab

lemma convex_chamber : Convex ℝ (chamber s x) := by
  rw [chamber_eq]
  refine convex_room.inter (convex_iInter fun w => convex_iInter fun _ => ?_)
  split
  · exact convex_halfSpace_lt w.form.isLinear _
  · exact convex_halfSpace_gt w.form.isLinear _

section
variable [Fintype ι]

lemma open_room : IsOpen (room ι) :=
  by
    unfold room
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

lemma open_chamber : IsOpen (chamber s x) := by
  rw [chamber_eq]
  refine open_room.inter (isOpen_biInter_finset fun w _ => ?_)
  split
  · exact isOpen_lt w.form.continuous_of_finiteDimensional continuous_const
  · exact isOpen_lt continuous_const w.form.continuous_of_finiteDimensional

lemma chamber_nhds (hx : x ∈ off s) : chamber s x ∈ 𝓝 x :=
  open_chamber.mem_nhds ⟨hx,.refl⟩

lemma open_off (s : Finset (Wall ι)) : IsOpen (off s) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => mem_of_superset (chamber_nhds hx) fun _ hy => hy.1

lemma samePiece_of_preconnected {u : Set (ι → ℝ)} (hu : IsPreconnected u) (hs : u ⊆ off s)
    (hx : x ∈ u) (hy : y ∈ u) : SamePiece s x y := by
  have fail {x y} (hx : x ∈ u) (hy : y ∈ u) (w : Wall ι) (hw : w ∈ s)
      (h : w.form x < w.level) : w.form y < w.level := by
    by_contra! h'
    obtain ⟨z,hz,e⟩ := hu.intermediate_value hx hy
      w.form.continuous_of_finiteDimensional.continuousOn ⟨h.le,h'⟩
    exact (hs hz).2 w hw e
  exact fun w hw => ⟨fail hx hy w hw,fail hy hx w hw⟩

lemma samePiece_of_ball {r : ℝ} (hx : closedBall x r ⊆ off s)
    (hy : dist x y ≤ r) : SamePiece s x y :=
  samePiece_of_preconnected (convex_closedBall x r).isPreconnected hx
    (mem_closedBall_self (dist_nonneg.trans hy)) (mem_closedBall'.mpr hy)

end

/-! ### Wall operations -/

def Wall.face (i : ι) (a : ℝ) : Wall ι where
  form := LinearMap.proj i
  ne_zero h := by
    simpa using DFunLike.congr_fun h (fun _ => 1)
  level := a

def Wall.pull (w : Wall κ) {L : (ι → ℝ) →ₗ[ℝ] κ → ℝ}
    (hL : Function.Surjective L) (b : κ → ℝ) : Wall ι where
  form := w.form.comp L
  level := w.level - w.form b
  ne_zero h := by
    apply w.ne_zero
    refine LinearMap.ext fun y => ?_
    obtain ⟨z,rfl⟩ := hL y
    exact DFunLike.congr_fun h z

def pull (t : Finset (Wall κ)) {L : (ι → ℝ) →ₗ[ℝ] κ → ℝ}
    (hL : Function.Surjective L) (b : κ → ℝ) : Finset (Wall ι) :=
  t.image (fun w => w.pull hL b)

section
variable {u : Finset (Wall κ)} {L : (ι → ℝ) →ₗ[ℝ] κ → ℝ}
  {hL : Function.Surjective L} {b : κ → ℝ}

lemma card_pull : (pull u hL b).card ≤ u.card := Finset.card_image_le

lemma pull_ne (hx : x ∈ off (pull u hL b)) {w : Wall κ} (hw : w ∈ u) :
    w.form (L x + b) ≠ w.level := by
  rw [map_add]
  exact fun h => hx.2 (w.pull hL b) (Finset.mem_image_of_mem _ hw)
    (show w.form (L x) = w.level - w.form b from eq_sub_of_add_eq h)

lemma SamePiece.pull (h : SamePiece (pull u hL b) x y) :
    SamePiece u (L x + b) (L y + b) := by
  intro w hw
  rw [map_add, map_add, ← lt_sub_iff_add_lt, ← lt_sub_iff_add_lt]
  exact h (w.pull hL b) (Finset.mem_image_of_mem _ hw)

end

variable [Fintype ι]

def frame (s : Finset (Wall ι)) :=
  s ∪ (Finset.univ.image fun i => Wall.face i 0) ∪
    (Finset.univ.image fun i => Wall.face i 1)

lemma subset_frame : s ⊆ frame s :=
  Finset.subset_union_left.trans Finset.subset_union_left

lemma card_frame : (frame s).card ≤ s.card + 2 * Fintype.card ι := by
  rw [two_mul, ← add_assoc, ← Finset.card_univ]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _))
    Finset.card_image_le)

lemma zero_frame (i : ι) : Wall.face i 0 ∈ frame s :=
  Finset.mem_union_left _ <| Finset.mem_union_right _ <|
    Finset.mem_image_of_mem _ (Finset.mem_univ i)

lemma one_frame (i : ι) : Wall.face i 1 ∈ frame s :=
  Finset.mem_union_right _ <| Finset.mem_image_of_mem _ (Finset.mem_univ i)

lemma off_of_frame (hx : x ∈ half ι)
    (hy : ∀ w ∈ frame s, w.form y ≠ w.level) (hxy : SamePiece (frame s) x y) :
    y ∈ off s := by
  refine ⟨fun i => ?_, fun w hw => hy w (subset_frame hw)⟩
  have ge : 0 ≤ y i :=
    le_of_not_gt fun h => (hx i).1.not_gt ((hxy _ (zero_frame i)).mpr h)
  exact ⟨ge.lt_of_ne' (hy _ (zero_frame i)), (hxy _ (one_frame i)).mp (hx i).2⟩

/-! ### Volume estimates -/

omit [Fintype ι] in
lemma half_pi : half ι = univ.pi (fun _ => Ico 0 1) := by
  ext
  simp [half]

lemma volume_half : volume (half ι) = 1 := by simp [half_pi,volume_pi_pi]

lemma norm_half (hx : x ∈ half ι) : ‖x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [Real.norm_of_nonneg (hx i).1]
    exact (hx i).2.le

def edge (s : Finset (Wall ι)) (r : ℝ) :=
  {x ∈ half ι | ¬ closedBall x r ⊆ off s}

def strip (w : Wall ι) (r : ℝ) :=
  {x ∈ half ι | |w.form x - w.level| ≤ ‖w.form.toContinuousLinearMap‖ * r}

lemma edge_strips (s : Finset (Wall ι)) (r : ℝ) :
    edge s r ⊆ ⋃ w ∈ frame s, strip w r := by
  rintro x ⟨hx,h⟩
  by_contra hh
  apply h
  intro y hy
  have hw (w : Wall ι) (h : w ∈ frame s) :
      w.form y ≠ w.level ∧ (w.form x < w.level ↔ w.form y < w.level) := by
    let L := w.form.toContinuousLinearMap
    have far : ‖L‖ * r < |w.form x - w.level| :=
      lt_of_not_ge fun he => hh (mem_iUnion₂.mpr ⟨w,h,hx,he⟩)
    have close : |w.form y - w.form x| ≤ ‖L‖ * r :=
      by
        rw [←map_sub]
        exact (L.le_opNorm (y - x)).trans
          (mul_le_mul_of_nonneg_left (by rw [←dist_eq_norm]; exact hy) (norm_nonneg _))
    rcases lt_abs.mp far with l|l
    · have xx : w.level < w.form x := by linarith [abs_nonneg (w.form y - w.form x)]
      have yy : w.level < w.form y := by linarith [(abs_le.mp close).1]
      exact ⟨yy.ne', iff_of_false xx.not_gt yy.not_gt⟩
    · have xx : w.form x < w.level := by linarith [abs_nonneg (w.form y - w.form x)]
      have yy : w.form y < w.level := by linarith [(abs_le.mp close).2]
      exact ⟨yy.ne, iff_of_true xx yy⟩
  exact off_of_frame hx (fun w h => (hw w h).1) (fun w h => (hw w h).2)

def shellK (ι : Type) [Fintype ι] :=
  1 + 3 * volume.real (closedBall (0 : ι → ℝ) (1 + 2))

lemma shellK_pos : 0 < shellK ι := by unfold shellK; positivity

open CurvePeriods.Pair.Tray in
lemma strip_volume (w : Wall ι) {r : ℝ} (hr : 0 < r) :
    volume (strip w r) ≤ ENNReal.ofReal (shellK ι * r) := by
  let L := w.form.toContinuousLinearMap
  have np : 0 < ‖L‖ := norm_pos_iff.mpr (by simpa [L] using w.ne_zero)
  let g := ‖L‖⁻¹ • L
  have eg : ‖g‖ = 1 := by
    unfold g
    rw [norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ np.ne']
  obtain ⟨u,hu⟩ := g.exists_mul_lt_of_lt_opNorm
    (r := 1 / 2) (by norm_num) (by rw [eg]; norm_num)
  have hp : 0 < ‖g u‖ := lt_of_le_of_lt (by positivity) hu
  let v := (g u)⁻¹ • u
  have hv : g v = 1 := by
    unfold v
    rw [map_smul,smul_eq_mul,
      inv_mul_cancel₀ (norm_pos_iff.mp hp)]
  have nv : ‖v‖ ≤ 2 := by
    unfold v
    rw [norm_smul,norm_inv,inv_mul_le_iff₀ hp]
    linarith
  let f : Rows Unit ι := ContinuousLinearMap.pi fun _ => g
  let c := ‖L‖⁻¹ * w.level
  have sub : strip w r ⊆ slab f 1 () c r := by
    rintro x ⟨hx,hh⟩
    refine ⟨norm_half hx, ?_⟩
    change |‖L‖⁻¹ * L x - ‖L‖⁻¹ * w.level| ≤ r
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr np),inv_mul_le_iff₀ np]
    exact hh
  have bd := slab_size f 1 () c hr (v := v) hv nv
  refine (measure_mono sub).trans ?_
  rw [← ofReal_measureReal (slab_finite ..).ne]
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_iff₀ hr).mp (bd.trans (le_add_of_nonneg_left zero_le_one))

def edgeK (ι : Type) [Fintype ι] :=
  shellK ι * (1 + 2 * Fintype.card ι)

lemma edgeK_pos : 0 < edgeK ι := mul_pos shellK_pos (by positivity)

lemma edge_volume (s : Finset (Wall ι)) {r : ℝ} (hr : 0 < r) :
    volume (edge s r) ≤ ENNReal.ofReal (edgeK ι * (1 + s.card) * r) := by
  refine (measure_mono (edge_strips s r)).trans ((measure_biUnion_finset_le ..).trans
    ((Finset.sum_le_sum fun w _ => strip_volume w hr).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc,mul_comm _ (shellK ι), edgeK, mul_assoc (shellK ι) _ (1 + _)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ shellK_pos.le) hr.le
  refine (Nat.cast_le.mpr (card_frame (s := s))).trans ?_
  push_cast
  nlinarith [show (0:ℝ) ≤ s.card * Fintype.card ι by positivity]

lemma full_off (s : Finset (Wall ι)) : volume (half ι \ off s) = 0 := by
  have h : Tendsto (fun r => ENNReal.ofReal (edgeK ι * (1 + s.card) * r))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul
      (edgeK ι * (1 + s.card)) |> ENNReal.tendsto_ofReal
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (measure_mono (show half ι \ off s ⊆ edge s r from
    fun _ hx => ⟨hx.1,fun hb => hx.2 (hb (mem_closedBall_self hr.le))⟩)).trans
    (edge_volume s hr)

lemma volume_off (s : Finset (Wall ι)) : volume (off s) = 1 := by
  rw [← volume_half (ι := ι)]
  apply measure_congr
  have h : (half ι \ off s)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (full_off s)
  filter_upwards [h] with _ hx
  exact propext ⟨fun ho => off_half ho, fun ha => by_contra fun hn => hx ⟨ha,hn⟩⟩

variable {g h : Matrix ι ι ℝ} {f e : (ι → ℝ) → ι → ℝ}

/-! ### Distortion -/

def warpK (ι : Type) [Fintype ι] (K : ℝ) :=
  2 * edgeK ι * (1 + |K|)

lemma warpK_pos (K : ℝ) : 0 < warpK ι K :=
  mul_pos (mul_pos (by norm_num) edgeK_pos) (by positivity)

lemma dist_half (hx : x ∈ half ι) (hy : y ∈ half ι) : dist x y ≤ 1 := by
  rw [dist_pi_le_iff zero_le_one]
  exact fun i => Real.dist_le_of_mem_Icc (Ico_subset_Icc_self (hx i))
    (Ico_subset_Icc_self (hy i)) |>.trans (by simp)

lemma Model.warp (hf : Model s g f) {K : ℝ} (hs : (s.card : ℝ) ≤ K) (z : ι → ℝ) :
    ‖g *ᵥ z‖ ≤ warpK ι K * ‖z‖ := by
  have wp : 0 < warpK ι K := warpK_pos K
  have small : volume (edge s (warpK ι K)⁻¹) < volume (half ι) := by
    rw [volume_half]
    refine (edge_volume s (inv_pos.mpr wp)).trans_lt ?_
    rw [ENNReal.ofReal_lt_one, mul_inv_lt_iff₀ wp, one_mul, warpK, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hs.trans (le_abs_self K)))
      edgeK_pos.le).trans_lt (lt_mul_of_one_lt_left (mul_pos edgeK_pos (by positivity)) one_lt_two)
  obtain ⟨x,hx,h⟩ := not_subset.mp (mt measure_mono small.not_ge)
  have ball : closedBall x (warpK ι K)⁻¹ ⊆ off s := by_contra fun hn => h ⟨hx,hn⟩
  have hx' := ball (mem_closedBall_self (by positivity))
  obtain rfl | hz := eq_or_ne z 0
  · simp
  have np := norm_pos_iff.mpr hz
  let y := x - (warpK ι K * ‖z‖)⁻¹ • z
  have close : dist x y ≤ (warpK ι K)⁻¹ := by
    rw [dist_eq_norm, show x-y = _ from sub_sub_cancel x _,
      norm_smul, Real.norm_of_nonneg (by positivity), mul_inv, mul_assoc,
      inv_mul_cancel₀ np.ne', mul_one]
  have hy := ball (mem_closedBall'.mpr close)
  have d : dist (f x) (f y) ≤ 1 := dist_half (hf.maps _ hx') (hf.maps _ hy)
  rwa [dist_eq_norm, hf.affine _ hx' _ hy (samePiece_of_ball ball close),
    show x-y = _ from sub_sub_cancel x _, mulVec_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one] at d

/-! ### Jacobians -/

variable [DecidableEq ι]

def linear (g : Matrix ι ι ℝ) := (Matrix.toLin' g).toContinuousLinearMap

lemma linear_apply : linear g x = g *ᵥ x := rfl

lemma Model.local_eq (hf : Model s g f) (hx : x ∈ off s) :
    f =ᶠ[𝓝 x] fun y => linear g y + (f x - linear g x) := by
  filter_upwards [chamber_nhds hx] with y hy
  have h := hf.affine _ hy.1 _ hx hy.2.symm
  rw [←linear_apply,map_sub] at h
  rw [add_sub, ←sub_add_eq_add_sub, ←h, sub_add_cancel]

lemma Model.hasFDerivAt (hf : Model s g f) (hx : x ∈ off s) : HasFDerivAt f (linear g) x :=
  ((linear g).hasFDerivAt.add_const _).congr_of_eventuallyEq (hf.local_eq hx)

lemma model_of_deriv (map : MapsTo f (off s) (half ι)) (inj : InjOn f (off s))
    (der : ∀ x ∈ off s, HasFDerivAt f (linear g) x) :
    Model s g f := by
  refine ⟨fun _ hx => map hx, inj, fun x hx y hy he => ?_⟩
  obtain ⟨a,ha⟩ := (open_chamber (s := s) (x := x)).exists_eq_add_of_fderiv_eq
    convex_chamber.isPreconnected
    (fun z hz => (der z hz.1).differentiableAt.differentiableWithinAt)
    (linear g).differentiable.differentiableOn
    (fun z hz => (der z hz.1).fderiv.trans (linear g).hasFDerivAt.fderiv.symm)
  rw [ha ⟨hx,.refl⟩,ha ⟨hy,he⟩,add_sub_add_right_eq_sub,← map_sub]
  rfl

lemma det_linear : (linear g).det = g.det := by
  change LinearMap.det (Matrix.toLin' g) = _
  simp

lemma unit (hg : |g.det| = 1) : IsUnit g.det :=
  isUnit_iff_ne_zero.mpr (abs_ne_zero.mp (hg ▸ one_ne_zero))

lemma det_inv (hg : |g.det| = 1) : |(g⁻¹).det| = 1 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, hg, inv_one]

lemma back (hg : |g.det| = 1) (x : ι → ℝ) : linear g⁻¹ (linear g x) = x := by
  rw [linear_apply,linear_apply,mulVec_mulVec,nonsing_inv_mul _ (unit hg),one_mulVec]

lemma forth (hg : |g.det| = 1) (x : ι → ℝ) : linear g (linear g⁻¹ x) = x := by
  rw [linear_apply,linear_apply,mulVec_mulVec,mul_nonsing_inv _ (unit hg),one_mulVec]

lemma linear_surj (hg : |g.det| = 1) : Function.Surjective (linear g) :=
  fun y => ⟨_,forth hg y⟩

lemma Model.open_image (hf : Model s g f) (hg : |g.det| = 1) :
    IsOpen (f '' off s) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  have c : Tendsto (fun z => x + linear g⁻¹ (z - f x)) (𝓝 (f x)) (𝓝 x) := by
    simpa using (show Continuous (fun z => x + linear g⁻¹ (z - f x)) by fun_prop).tendsto (f x)
  filter_upwards [c (open_off s |>.mem_nhds hx), c.eventually (hf.local_eq hx)] with y hy e
  refine ⟨_,hy,?_⟩
  rw [e,map_add,forth hg]
  abel

lemma Model.image_room (hf : Model s g f) (hg : |g.det| = 1) :
    f '' off s ⊆ room ι := by
  have sub := interior_maximal (show f '' off s ⊆ half ι from
    image_subset_iff.mpr fun _ hx => hf.maps _ hx) (hf.open_image hg)
  rw [half_pi, interior_pi_set finite_univ] at sub
  simpa [interior_Ico, room,Set.pi] using sub

lemma Model.volume_image (hf : Model s g f) (hg : |g.det| = 1)
    {u : Set (ι → ℝ)} (hu : u ⊆ off s) (hm : MeasurableSet u) :
    volume (f '' u) = volume u := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image _ hm
    (fun _ hx => (hf.hasFDerivAt (hu hx)).hasFDerivWithinAt) (hf.inj.mono hu)]
  simp [det_linear,hg]

lemma Model.image_ae (hf : Model s g f) (hg : |g.det| = 1) :
    (f '' off s) =ᵐ[volume] room ι := by
  have eq := hf.volume_image hg Subset.rfl (open_off s).measurableSet
  rw [volume_off] at eq
  have le : volume (room ι) ≤ 1 := (measure_mono room_sub).trans_eq volume_half
  exact ae_eq_of_subset_of_measure_ge (hf.image_room hg) (le.trans eq.ge)
    (hf.open_image hg).measurableSet.nullMeasurableSet (lt_of_le_of_lt le (by simp)).ne

lemma Model.volume_pre (hf : Model s g f) (hg : |g.det| = 1)
    {r : Set (ι → ℝ)} (hr : MeasurableSet r) :
    MeasurableSet (off s ∩ f ⁻¹' r) ∧ volume (off s ∩ f ⁻¹' r) = volume (room ι ∩ r) := by
  have c : ContinuousOn f (off s) :=
    fun _ hx => (hf.hasFDerivAt hx).continuousAt.continuousWithinAt
  have hm : MeasurableSet (off s ∩ f ⁻¹' r) := by
    have m := (MeasurableEmbedding.subtype_coe (open_off s).measurableSet).measurableSet_image'
      (c.domRestrict.measurable hr)
    simpa [domRestrict_eq,preimage_comp,image_preimage_eq_inter_range,inter_comm] using m
  refine ⟨hm,?_⟩
  rw [← hf.volume_image hg inter_subset_left hm, image_inter_preimage]
  exact measure_congr ((hf.image_ae hg).inter (ae_eq_refl _))

/-! ### Composing models -/

/-- Offsets indexed by panels. -/
lemma Model.address (hf : Model s g f) :
    ∃ b : (s → Bool) → ι → ℝ, ∀ x ∈ off s, f x = linear g x + b (panel s x) := by
  let b (p : s → Bool) :=
    let x := Function.invFunOn (panel s) (off s) p
    f x - linear g x
  refine ⟨b,fun x hx => ?_⟩
  have mem := mem_image_of_mem (panel s) hx
  obtain ⟨m,e⟩ := Function.invFunOn_pos mem
  have h := hf.affine _ hx _ m (samePiece_iff.mpr e.symm)
  rw [←linear_apply,map_sub] at h
  dsimp [b]
  rw [add_sub, ←sub_add_eq_add_sub, ←h, sub_add_cancel]

lemma Model.bank (hf : Model s g f) :
    ∃ B : Finset (ι → ℝ), B.card ≤ 2^s.card ∧
      ∀ x ∈ off s, ∃ b ∈ B, f x = linear g x + b := by
  obtain ⟨b,hb⟩ := hf.address
  refine ⟨Finset.univ.image b, Finset.card_image_le.trans (by simp),
    fun x hx => ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ _),hb x hx⟩⟩

lemma linear_surj' (hg : |g.det| = 1) :
    Function.Surjective (linear g).toLinearMap := linear_surj hg

lemma linear_mul : linear (h*g) = (linear h).comp (linear g) := by
  ext x; simp [linear_apply]

lemma Model.combine (hf : Model s g f) (hg : |g.det| = 1) (he : Model t h e) :
    ∃ u : Finset (Wall ι), u.card ≤ s.card + 2^s.card * t.card ∧
      off u ⊆ off s ∩ f ⁻¹' (off t) ∧ Model u (h*g) (e ∘ f) := by
  obtain ⟨B,hB,hb⟩ := hf.bank
  let v := pull t (linear_surj' hg)
  let u := s ∪ B.biUnion v
  have sub : off u ⊆ off s := off_anti Finset.subset_union_left
  have maps : MapsTo f (off u) (off t) := by
    intro x hx
    refine ⟨hf.image_room hg ⟨x,sub hx,rfl⟩,fun w hw => ?_⟩
    obtain ⟨b,hm,eq⟩ := hb x (sub hx)
    have vs : v b ⊆ u :=
      (Finset.subset_biUnion_of_mem v hm).trans Finset.subset_union_right
    rw [eq]
    exact pull_ne (off_anti vs hx) hw
  refine ⟨u, (Finset.card_union_le ..).trans (Nat.add_le_add le_rfl
    ((B.card_biUnion_le_card_mul v _ fun _ _ => card_pull).trans
      (Nat.mul_le_mul hB le_rfl))), subset_inter sub maps, model_of_deriv
      (fun _ hx => he.maps _ (maps hx)) (he.inj.comp (hf.inj.mono sub) maps) (fun x hx => ?_)⟩
  rw [linear_mul]
  exact (he.hasFDerivAt (maps hx)).comp x (hf.hasFDerivAt (sub hx))

/-! ### Inverting -/

lemma Model.reverse (hf : Model s g f) (hg : |g.det| = 1) :
    ∃ t e, (t : Finset (Wall ι)).card ≤ 2^s.card * (s.card + 2 * Fintype.card ι) ∧
      Model t g⁻¹ e ∧ MapsTo e (off t) (off s) ∧ LeftInvOn e f (off s) ∧ RightInvOn e f (off t) := by
  obtain ⟨B,hB,hb⟩ := hf.bank
  let v (b : ι → ℝ) := pull (frame s) (linear_surj' (det_inv hg)) (-linear g⁻¹ b)
  let t := B.biUnion v
  have move {x y} (hx : x ∈ off s) (hy : y ∈ off t) (same : SamePiece t (f x) y) :
      ∃ z ∈ off s, f z = y ∧ x - z = linear g⁻¹ (f x - y) := by
    obtain ⟨b,hm,eq⟩ := hb x hx
    have vs := Finset.subset_biUnion_of_mem v hm
    let z := linear g⁻¹ y + -linear g⁻¹ b
    have pair : SamePiece (frame s) (linear g⁻¹ (f x) + -linear g⁻¹ b) z :=
      (same.mono vs).pull
    have rep : linear g⁻¹ (f x) + -linear g⁻¹ b = x := by rw [eq,map_add,back hg]; abel
    rw [rep] at pair
    have hz := off_of_frame (off_half hx) (fun _ hw => pull_ne (off_anti vs hy) hw) pair
    have shift : x - z = linear g⁻¹ (f x - y) := by
      unfold z
      conv_lhs => lhs; rw [←rep]
      rw [add_sub_add_right_eq_sub,map_sub]
    refine ⟨z,hz,?_,shift⟩
    have e := hf.affine _ hx z hz (pair.mono subset_frame)
    rw [shift,←linear_apply,forth hg] at e
    exact sub_right_inj.mp e
  have cover : off t ⊆ f '' off s := by
    have ae := hf.image_ae hg
    intro y hy
    -- Some point of the same chamber is hit (measure-theoretically all of it).
    have ne : ((f '' off s) ∩ chamber t y).Nonempty := by
      have pos : 0 < volume ((f '' off s) ∩ chamber t y) := by
        rw [measure_congr (ae.inter (ae_eq_refl _)), inter_eq_right.mpr (fun _ h => h.1.1)]
        exact open_chamber.measure_pos volume ⟨y,hy,.refl⟩
      exact nonempty_of_measure_ne_zero pos.ne'
    obtain ⟨_,⟨x,hx,rfl⟩,_,same⟩ := ne
    obtain ⟨z,hz,ez,_⟩ := move hx hy same.symm
    exact ⟨z,hz,ez⟩
  let e := Function.invFunOn f (off s)
  have maps : MapsTo e (off t) (off s) := fun _ hy => Function.invFunOn_mem (cover hy)
  have left : LeftInvOn e f (off s) := hf.inj.leftInvOn_invFunOn
  have right : RightInvOn e f (off t) := fun _ hy => (Function.invFunOn_pos (cover hy)).2
  refine ⟨t,e,(B.card_biUnion_le_card_mul v _ fun _ _ => card_pull).trans
    (Nat.mul_le_mul hB card_frame), ⟨fun _ hx => off_half (maps hx),
      right.injOn, fun x hx y hy same => ?_⟩, maps,left,right⟩
  obtain ⟨z,hz,ez,shift⟩ := move (maps hx) hy (by rw [right hx]; exact same)
  rw [right hx] at shift
  simpa only [linear_apply, show z = e y from (by rw [←ez,left hz])] using shift

theorem models : ModelResults ι where
  open_off := open_off
  full_off := full_off
  piece_criterion map inj :=
    ⟨fun hf _ hx => hf.hasFDerivAt hx, model_of_deriv (fun x => map x) inj⟩
  image hg hf := by
    obtain ⟨t,e,_,_,maps,_,right⟩ := hf.reverse hg
    exact ⟨hf.open_image hg,hf.image_room hg,t,fun _ hx => ⟨_,maps hx,right hx⟩⟩
  volume_preserving hg hf := hf.volume_pre hg

end OAI.NumberTheory.Transcendence.PeriodBounds.Cube

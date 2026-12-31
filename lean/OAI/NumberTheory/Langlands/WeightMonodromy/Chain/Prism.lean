module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Dominance
public import OAI.Analysis.Langlands.Square.Slice
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Polar prisms

Temperature-plane patches and integration of axial payoffs supported
on them; wedge deficit and active-lane weights in normalized coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

open Filter
open scoped ENNReal

namespace Job

open Analysis.Langlands

variable (J : Job)

/-- Temperature-plane patch over negative-log radii I. -/
def patch (S : Set Angle) (I : Set ℝ) :=
  {z | 0 < D z ∧ D z = J.x z ∧ J.bearing z ∈ S ∧ -Real.log (D z) ∈ I}

lemma patch_meas {S I} (hs : MeasurableSet S) (hi : MeasurableSet I) :
    MeasurableSet (J.patch S I) := by
  have d := continuous_D.measurable
  have x : Measurable J.x := (continuous_proj _).measurable
  have b : Measurable J.bearing :=
    measurable_const.prodMk ((continuous_proj _).measurable.div x)
  exact (measurableSet_lt measurable_const d).inter
    ((measurableSet_eq_fun d x).inter ((b hs).inter (d.log.neg hi)))

lemma patch_repr {S I z} (hz : z ∈ J.patch S I) :
    D z • dir (J.bearing z) = z := by
  apply (rot J.face).symm.injective
  rw [map_smul]
  simp only [bearing,dir,LinearIsometryEquiv.symm_apply_apply,← hz.2.1]
  apply Complex.ext
  · rw [re_rot_symm, Complex.smul_re, smul_eq_mul, mul_one]; exact hz.2.1
  · rw [im_rot_symm, Complex.smul_im, smul_eq_mul]
    exact mul_div_cancel₀ _ hz.1.ne'


lemma x_coord_eq {p : Xi} (hp : p.1 ∈ arcOpen) :
    radius p = J.x (coord p) ↔ p.1.1 = J.face := by
  rw [x,coord,proj_smul]
  constructor
  · intro h
    by_contra k
    exact (mul_lt_of_lt_one_right (radius_pos p) (proj_dir_lt _ hp (Ne.symm k))).ne h.symm
  · intro h; rw [← h, proj_dir, mul_one]

lemma bearing_coord {p : Xi} (h : p.1.1 = J.face) : J.bearing (coord p) = p.1 := by
  rw [bearing,x,w,coord,← h,proj_smul,proj_smul,proj_dir,proj_next_dir,
    mul_one,mul_div_cancel_left₀ _ (radius_pos p).ne']

lemma patch_coord {S} (hs : S ⊆ J.cone) {p : Xi} (hp : p.1 ∈ arcOpen) (I) :
    coord p ∈ J.patch S I ↔ p ∈ S ×ˢ I := by
  simp only [patch,mem_ofPred_eq,D_coord (arcOpen_subset_arc hp),radius_pos,true_and,
    J.x_coord_eq hp]
  rw [show -Real.log (radius p) = p.2 by simp [radius]]
  constructor
  · rintro ⟨e,h⟩; rwa [J.bearing_coord e] at h
  · intro h
    have e := (hs h.1).1
    exact ⟨e,by rw [J.bearing_coord e]; exact h⟩

lemma prism {S I} (ms : MeasurableSet S) (hs : S ⊆ J.cone)
    (mi : MeasurableSet I) (fin : volume I ≠ ⊤)
    {f : ℝ × ℂ → ℝ} (mf : Measurable f) (hn : ∀ z, 0 ≤ f z) {K : ℝ}
    (inside : ∀ z ∈ J.patch S I, Integrable (fun x => f (x,z)) ∧
      (∫ x, f (x,z)) = K * D z ^ 2)
    (outside : ∀ z ∉ J.patch S I, ∀ x, f (x,z) = 0) :
    Integrable f (volume.prod slice) ∧
      (∫ z, f z ∂(volume.prod slice)) = K * (Square.area * (ω.real S * volume.real I)) := by
  let F := (J.patch S I).indicator (fun z => K * D z ^ 2)
  have mF : Measurable F :=
    (measurable_const.mul (continuous_D.measurable.pow_const 2)).indicator (J.patch_meas ms mi)
  have axis (z) : Integrable (fun x => f (x,z)) ∧ (∫ x, f (x,z)) = F z := by
    by_cases h : z ∈ J.patch S I
    · rw [show F z = _ from indicator_of_mem h _]; exact inside z h
    · simp [outside z h,F,h]

  have eq : (fun p => F (coord p) / radius p ^ 2)
      =ᵐ[rays] (S ×ˢ I).indicator (fun _ => K) := by
    filter_upwards [ae_rays] with p hp
    dsimp [F]
    by_cases h : p ∈ S ×ˢ I
    · rw [indicator_of_mem h,indicator_of_mem ((J.patch_coord hs hp I).mpr h),
        D_coord (arcOpen_subset_arc hp),mul_div_cancel_right₀ _ (pow_ne_zero _ (radius_pos p).ne')]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt (J.patch_coord hs hp I).mp h),zero_div]
  have n : Integrable f (volume.prod slice) := by
    rw [integrable_prod_iff' mf.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (fun _ => (axis _).1),?_⟩
    simp_rw [Real.norm_of_nonneg (hn _), (axis _).2]
    rw [integrable_slice_iff mF,integrable_congr eq,integrable_indicator_iff (ms.prod mi)]
    refine integrableOn_const ?_
    rw [rays,Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) fin
  refine ⟨n,?_⟩
  rw [integral_prod_symm f n]
  simp_rw [(axis _).2]
  rw [integral_slice mF,integral_congr_ae eq,integral_indicator (ms.prod mi),
    setIntegral_const,rays,Measure.real,Measure.prod_prod,ENNReal.toReal_mul,smul_eq_mul]
  simp only [Measure.real]
  ring

end Job

namespace Stencil.Rig

private lemma absIntegral (r : ℝ) (hr : 0 ≤ r) : (∫ x in Icc (-r) r, |x|) = r^2 := by
  open intervalIntegral in
  have a : (∫ x in -r..(0:ℝ), |x|) = ∫ x in -r..(0:ℝ), -x :=
    integral_congr (fun x hx => abs_of_nonpos
      ((uIcc_of_le (neg_nonpos.mpr hr) ▸ hx : x ∈ Icc (-r) 0).2))
  have b : (∫ x in (0:ℝ)..r, |x|) = ∫ x in (0:ℝ)..r, x :=
    intervalIntegral.integral_congr (fun x hx => abs_of_nonneg
      ((uIcc_of_le hr ▸ hx : x ∈ Icc 0 r).1))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_abs.intervalIntegrable (-r) 0) (continuous_abs.intervalIntegrable 0 r),
    a,b,intervalIntegral.integral_neg,integral_id,integral_id]
  ring

variable (J : Job)

lemma wedge_eq : wedge J =
    Prod.snd ⁻¹' (J.patch J.home (J.band 1)) ∩ {z | |z.1| ≤ (1+2*J.ε)*D z.2} := by
  ext ⟨x,z⟩
  simp only [wedge,mem_ofPred_eq,mem_inter_iff,mem_preimage,Job.patch]
  have e (h : 0 < D z) : -Real.log (D z) ∈ J.band 1 ↔ 1 < D z ∧ D z < J.Q := by
    rw [J.band_mem zero_lt_one, neg_neg, Real.exp_log h, one_mul]
  constructor
  · rintro ⟨a,b,c,d,l⟩
    have h := zero_lt_one.trans c
    exact ⟨⟨h,a,b,(e h).mpr ⟨c,d⟩⟩,l⟩
  · rintro ⟨⟨h,a,b,m⟩,l⟩
    obtain ⟨c,d⟩ := (e h).mp m
    exact ⟨a,b,c,d,l⟩

lemma flag_total : Integrable (flag J) (volume.prod slice) ∧
    (∫ z, flag J z ∂(volume.prod slice)) = (1+2*J.ε)^2 * (area * J.area) := by
  rw [Job.area,← J.band_length 1]
  apply J.prism J.home_sec.meas J.home_sec.subset measurableSet_Ioo measure_Ioo_lt_top.ne
  · rw [flag,wedge_eq]
    exact measurable_fst.norm.indicator
      ((measurable_snd (J.patch_meas J.home_sec.meas measurableSet_Ioo)).inter
        (measurableSet_le measurable_fst.norm
          (measurable_const.mul (continuous_D.measurable.comp measurable_snd))))
  · exact indicator_nonneg (fun _ _ => abs_nonneg _)
  · intro z hz
    let r := (1+2*J.ε)*D z
    have e : (fun x => flag J (x,z)) = (Icc (-r) r).indicator (fun x => |x|) := by
      change z ∈ J.patch J.home (J.band 1) at hz
      ext; rw [flag,wedge_eq]
      simp [indicator,hz,abs_le,r]
    rw [e,integrable_indicator_iff measurableSet_Icc,integral_indicator measurableSet_Icc,
      absIntegral r (mul_nonneg (by linarith [J.εpos]) (D_nonneg _))]
    exact ⟨continuous_abs.integrableOn_Icc,mul_pow _ _ _⟩
  · intro z hz x
    rw [flag,wedge_eq]
    exact indicator_of_notMem (fun h => hz h.1) _

end Stencil.Rig

namespace Stencil

variable {J : Job} (P : Stencil J)

/-- Input radial tile in negative log. -/
def row (s : Spot) (i : P.points) :=
  (fun y => y + Real.log s.q) ⁻¹' P.tile i

def side (k : Bool) (r : ℝ) :=
  if k then Ioo 0 r else Ioo (-r) 0

lemma side_meas (k r) : MeasurableSet (side k r) := by
  unfold side; split <;> exact measurableSet_Ioo

lemma side_length (k) (r : ℝ) :
    volume (side k r) = ENNReal.ofReal r := by
  cases k <;> simp [side]

lemma side_sign {k r x} (h : x ∈ side k r) : x ∈ Rig.signs k ∧ |x| ≤ r := by
  cases k
  · change x ∈ Ioo (-r) 0 at h
    exact ⟨h.2,(abs_of_neg h.2).trans_le (neg_le.mpr h.1.le)⟩
  · change x ∈ Ioo 0 r at h
    exact ⟨h.1,(abs_of_pos h.1).trans_le h.2.le⟩

def active (s : Spot) (l : P.Lane) : Set (ℝ × ℂ) :=
  Prod.snd ⁻¹' (J.patch (J.core s) (P.row s l.1)) ∩ {z | z.1 ∈ side l.2 (D z.2)}

def hitRate (s : Spot) (l : P.Lane) := (1-J.ε)/(s.q*l.1.val)

/-- Lower-hit weight on a lane. -/
def hit (s : Spot) (l : P.Lane) :=
  (P.active s l).indicator (fun z => P.hitRate s l * D z.2)

variable {s : Spot}

lemma row_meas (s i) : MeasurableSet (P.row s i) :=
  (P.tile_meas i).preimage (measurable_id'.add measurable_const)

lemma row_vol (s i) : volume (P.row s i) = volume (P.tile i) :=
  measure_preimage_add_right _ _ _

lemma active_meas (s l) : MeasurableSet (P.active s l) := by
  apply MeasurableSet.inter (measurable_snd (J.patch_meas
    (J.t.measurable_zone ..) (P.row_meas ..)))
  have d : Measurable (fun z : ℝ × ℂ => D z.2) := continuous_D.measurable.comp measurable_snd
  cases l.2
  · exact (measurableSet_lt d.neg measurable_fst).inter (measurableSet_lt measurable_fst measurable_const)
  · exact (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst d)

lemma hit_nonneg (hs : J.Fit s) (l) : ∀ z, 0 ≤ P.hit s l z :=
  indicator_nonneg (fun _ _ => mul_nonneg
    (div_nonneg (by linarith [J.tiny]) (mul_pos hs.pos (P.pos l.1)).le) (D_nonneg _))

lemma active_eq {z l r} (h : z ∈ P.active s l) (h' : z ∈ P.active s r) : l = r := by
  have i : l.1 = r.1 := P.tile_unique h.1.2.2.2 h'.1.2.2.2
  have a := (side_sign h.2).1
  have b := (side_sign h'.2).1
  apply Prod.ext i
  revert a b
  cases l.2 <;> cases r.2 <;> simp [Rig.signs] <;> intros <;> linarith

lemma active_cell (hs : J.Fit s) {z l} (h : z ∈ P.active s l) :
    P.Cell l.1 (D z.2 / s.q) := by
  have a := P.tile_cell l.1 _ h.1.2.2.2
  rw [neg_add,Real.exp_add,neg_neg,Real.exp_neg,Real.exp_log hs.pos,
    Real.exp_log h.1.1,← div_eq_mul_inv] at a
  exact a

lemma hit_le (hs : J.Fit s) (l z) : P.hit s l z ≤ 1 := by
  apply indicator_apply_le' _ (fun _ => zero_le_one)
  intro h
  have c := P.active_cell hs h
  have b : (1-J.ε)*(D z.2 / s.q) ≤ l.1.val := by
    linarith only [(abs_le.mp c.close).2,P.dtiny,J.τtiny,
      mul_le_mul_of_nonneg_left c.one J.εpos.le,J.εpos]
  rw [← mul_div_assoc,div_le_iff₀' hs.pos] at b
  rwa [hitRate,div_mul_eq_mul_div,div_le_one (mul_pos hs.pos (P.pos l.1))]

lemma hit_unique {l r z} (h : P.hit s l z ≠ 0) (k : P.hit s r z ≠ 0) : l = r :=
  P.active_eq (by_contra fun e => h (indicator_of_notMem e _))
    (by_contra fun e => k (indicator_of_notMem e _))

lemma hit_total (hs : J.Leaf s) (l) :
    Integrable (P.hit s l) (volume.prod slice) ∧
      (∫ z, P.hit s l z ∂(volume.prod slice)) =
        P.hitRate s l * (area * (ω.real (J.core s) * P.length l.1)) := by
  have vol := P.row_vol s l.1
  have len : P.length l.1 = volume.real (P.row s l.1) := (congrArg _ vol).symm
  rw [len]
  apply J.prism (f := P.hit s l) (J.t.measurable_zone ..) ((J.core_sub _).trans hs.sec.subset)
    (P.row_meas ..) (by rw [vol]; exact P.tile_fin _)
    ((measurable_const.mul (continuous_D.measurable.comp measurable_snd)).indicator (P.active_meas ..))
    (P.hit_nonneg hs.toFit l)
  · intro z hz
    change z ∈ J.patch (J.core s) (P.row s l.1) at hz
    have e : (fun x => P.hit s l (x,z)) =
        (side l.2 (D z)).indicator (fun _ => P.hitRate s l * D z) := by
      ext x
      rw [hit]
      by_cases h : x ∈ side l.2 (D z)
      · rw [indicator_of_mem h,indicator_of_mem (show (x,z) ∈ P.active s l from ⟨hz,h⟩)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show (x,z) ∉ P.active s l from fun e => h e.2)]
    rw [e,integrable_indicator_iff (side_meas ..),integral_indicator (side_meas ..),
      setIntegral_const,Measure.real,side_length,ENNReal.toReal_ofReal (D_nonneg _),smul_eq_mul]
    exact ⟨integrableOn_const (by rw [side_length]; exact ENNReal.ofReal_ne_top), by ring⟩
  · intro z hz x
    exact indicator_of_notMem (fun h => hz h.1) _

lemma hit_mass (hs : J.Leaf s) (l) :
    (1-J.ε)^2 * P.quota l ≤ s.q * l.1.val * ∫ z, P.hit s l z ∂(volume.prod slice) := by
  have e : 0 ≤ 1-J.ε := by linarith only [J.tiny]
  rw [(P.hit_total hs l).2,hitRate,← mul_assoc,
    mul_div_cancel₀ _ (mul_pos hs.toFit.pos (P.pos l.1)).ne',quota]
  linarith only [mul_le_mul_of_nonneg_left hs.core_mass
    (mul_nonneg (mul_nonneg e area_pos.le) (P.length_nonneg l.1))]

variable {P}

/-- Lane payoff support at normalized coordinates. -/
def Rig.share (g : Rig P) (s l) (z : Space) := P.hit s l (g.u z, z.snd)

lemma Rig.share_win (g : Rig P) (hs : J.Leaf s) {l z} (h : g.share s l z ≠ 0) :
    max g.root (g.poly s z) ≤ aff (g.key s l) z := by
  have m : (g.u z, z.snd) ∈ P.active s l :=
    by_contra fun e => h (indicator_of_notMem e (fun z => P.hitRate s l * D z.2))
  obtain ⟨sg,b⟩ := side_sign m.2
  exact g.dominates hs (P.active_cell hs.toFit m) m.1.2.2.1
    (by rw [mul_div_cancel₀ _ hs.toFit.pos.ne']; exact (J.patch_repr m.1).symm) b sg

end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain

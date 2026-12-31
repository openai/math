module

public import OAI.NumberTheory.Langlands.LMS.LMSHeightBeam
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Flow along center rays

If rays commute with an action (or a tensor product), so does flow along
them, on centered inputs. We use `CenterAPI` rather than full metric laws.
-/

public section
namespace OAI.NumberTheory.Langlands.LMS

open Langlands

open _root_.Filter Topology

lemma tendsto_flow {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]
    {d : ℝ → X} (hd : IsGeoRay d) (x : X) (t : ℝ) :
    Tendsto (fun s => interp x (d s) (t / s)) atTop (𝓝 (flow d x t)) := by
  obtain ⟨p,hp⟩ := hd.coherent.converges x t
  simpa [flow,hp.limUnder_eq] using hp

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  [CenterAPI.{u}]

lemma act_flow (e : A.Iso B) {a : ℝ → S A} {b : ℝ → S B}
    (ha : IsGeoRay a) (hb : IsGeoRay b)
    (h : ∀ s, 0 ≤ s → S.act e (a s) = b s)
    (x : S A) (t : ℝ) :
    S.act e (flow a x t) = flow b (S.act e x) t := by
  have hi : Isometry (S.act e) := .of_dist_eq (S.cen.dist_act e)
  refine tendsto_nhds_unique ((hi.continuous.tendsto _).comp (tendsto_flow ha x t))
    ((tendsto_flow hb _ t).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [Function.comp_apply,hi.interp,h s hs]

lemma center_mul_interp {x x' : S A} {y y' : S B}
    (hx : S.Centered x) (hx' : S.Centered x')
    (hy : S.Centered y) (hy' : S.Centered y')
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    S.mul (interp x x' t) (interp y y' t) = interp (S.mul x y) (S.mul x' y') t := by
  have ha := S.cen.convex A hx hx' ht ht'
  have hb := S.cen.convex B hy hy' ht ht'
  apply eq_interp ht ht'
  · apply le_of_sq_le_sq _ (by positivity)
    rw [S.cen.dist_mul_sq ha hx hb hy,
        dist_interp_left _ _ ht ht', dist_interp_left _ _ ht ht',
        mul_pow t (dist (S.mul x y) _), S.cen.dist_mul_sq hx hx' hy hy']
    exact le_of_eq (by ring)
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr ht') dist_nonneg)
    rw [S.cen.dist_mul_sq ha hx' hb hy',
        dist_interp_right _ _ ht ht', dist_interp_right _ _ ht ht',
        mul_pow (1-t) (dist (S.mul x y) _), S.cen.dist_mul_sq hx hx' hy hy']
    exact le_of_eq (by ring)

lemma tendsto_center_mul {ι : Type*} {l : Filter ι} [l.NeBot]
    {x : S A} {y : S B} {f : ι → S A} {g : ι → S B}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y))
    (h : ∀ᶠ i in l, S.Centered (f i) ∧ S.Centered (g i)) :
    Tendsto (fun i => S.mul (f i) (g i)) l (𝓝 (S.mul x y)) := by
  have hx := (S.cen.closed A).mem_of_tendsto hf (h.mono fun _ hi => hi.1)
  have hy := (S.cen.closed B).mem_of_tendsto hg (h.mono fun _ hi => hi.2)
  rw [tendsto_iff_dist_tendsto_zero] at hf hg ⊢
  have ht := ((hf.pow 2).add (hg.pow 2)).sqrt
  norm_num at ht
  apply ht.congr'
  filter_upwards [h] with i hi
  rw [← S.cen.dist_mul_sq hi.1 hx hi.2 hy, Real.sqrt_sq dist_nonneg]

lemma mul_flow {a : ℝ → S A} {b : ℝ → S B} {c : ℝ → S (A*B)}
    (ha : IsGeoRay a) (hb : IsGeoRay b) (hc : IsGeoRay c)
    (h : ∀ s, 0 ≤ s → S.mul (a s) (b s) = c s)
    (hac : ∀ s, 0 ≤ s → S.Centered (a s))
    (hbc : ∀ s, 0 ≤ s → S.Centered (b s))
    {x : S A} {y : S B} (hx : S.Centered x) (hy : S.Centered y)
    {t : ℝ} (ht : 0 ≤ t) :
    S.mul (flow a x t) (flow b y t) = flow c (S.mul x y) t := by
  have he : ∀ᶠ s in atTop, 0 ≤ s ∧ 0 ≤ t/s ∧ t/s ≤ 1 := by
    filter_upwards [eventually_gt_atTop t] with s hs
    have hp := ht.trans_lt hs
    exact ⟨hp.le,by positivity,(div_le_one hp).mpr hs.le⟩
  refine tendsto_nhds_unique
    (tendsto_center_mul (tendsto_flow ha x t) (tendsto_flow hb y t) ?_)
    ((tendsto_flow hc _ t).congr' ?_)
  · filter_upwards [he] with s hs
    exact ⟨S.cen.convex A hx (hac s hs.1) hs.2.1 hs.2.2,
      S.cen.convex B hy (hbc s hs.1) hs.2.1 hs.2.2⟩
  · filter_upwards [he] with s hs
    rw [center_mul_interp hx (hac s hs.1) hy (hbc s hs.1) hs.2.1 hs.2.2, h s hs.1]

end OAI.NumberTheory.Langlands.LMS

module

public import OAI.NumberTheory.Langlands.LMS.Stage.Ruler
public import OAI.NumberTheory.Langlands.LMS.HeightAPI
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Resizing a stage

We can keep the very same generic system, using a dilation.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LMS.Stage
namespace Ruler

open Geometry.Langlands

open _root_.Filter Topology

universe u v
variable {C : Ac.{u}} [Tensor C] [Rows C] {V : Type v} {n : V → ℝ}
  (S : Stage C n) {k : ℝ} {A : Row C}

def gr (hk : 0 < k) : Resize (S := S.G) 0 k S.G where
  toFun := dilate k
  pos := hk
  bijective _ := (dilateOrderIso hk).bijective
  dist_eq x y := dist_dilate x y hk.le
  le_iff _ _ := dilate_le_dilate_iff hk
  rk_eq x := by simpa using rk_dilate x hk.le
  map_center _ := by simp
  map_shift x := dilate_shift x hk.le
  map_act e x := (S.G.act_dilate e x _).symm
  map_sum h x y := (S.G.sum_dilate h x y _).symm
  map_mul x y := (S.G.mul_dilate x y _).symm

section

variable {v : V} {M : LMS C} (r : Resize (S := S.L v) 0 k M)

def sr : S.G.Solar M where
  toFun x := r (S.R v (dilate k⁻¹ x))
  dist_le x y := by
    rw [r.dist_eq]
    refine (mul_le_mul_of_nonneg_left ((S.R v).dist_le _ _) r.pos.le).trans_eq ?_
    rw [dist_dilate _ _ (inv_nonneg.mpr r.pos.le), mul_inv_cancel_left₀ r.pos.ne']
  dist_zero x := by
    rw [r.dist_zero, Section.zero_apply, Solar.dist_zero,
      dist_dilate_zero _ (inv_nonneg.mpr r.pos.le), mul_inv_cancel_left₀ r.pos.ne']
  map_shift x t := by
    rw [dilate_shift _ (inv_nonneg.mpr r.pos.le), Solar.map_shift, r.map_shift,
      mul_inv_cancel_left₀ r.pos.ne']
  map_act e x := by rw [← S.G.act_dilate, Solar.map_act, r.map_act]
  map_sum h x y := by rw [← S.G.sum_dilate, Solar.map_sum, r.map_sum]
  map_mul x y := by rw [← S.G.mul_dilate, Solar.map_mul, r.map_mul]

lemma sr_apply (x : S.G A) : sr S r (dilate k x) = r (S.R v x) := by
  change r (S.R v _) = _
  rw [dilate_dilate _ (inv_nonneg.mpr r.pos.le) r.pos.le,
    inv_mul_cancel₀ r.pos.ne', one_dilate]

lemma sr_J_dilate [JTheory.{u}] (x : S.G A) (z : S.L v A) :
    (sr S r).J (dilate k x) (r z) = k ^ 2 * (S.R v).J x z := by
  refine tendsto_nhds_unique ((sr S r).laws.J_seq ..)
    ((((S.R v).laws.J_seq x z).const_mul _).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [dilate_dilate _ ht r.pos.le, mul_comm t k, ← dilate_dilate _ r.pos.le ht,
    sr_apply, r.dist_eq, dist_dilate_zero _ r.pos.le]
  ring

lemma sr_J [JTheory.{u}] (x : S.G A) (z : M A) :
    (sr S r).J x z = k * (S.R v).J x (r.inv z) := by
  apply mul_left_cancel₀ r.pos.ne'
  rw [← (sr S r).laws.J_dilate _ _ r.pos.le, ← mul_assoc, ← sq, ← sr_J_dilate, r.apply_inv]

end

lemma distrib (hk : 0 < k) (x y : EReal) :
    ↑k * (x + y) = ↑k * x + ↑k * y :=
  EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hk.le) (EReal.coe_ne_top _) x y

def er (hk : 0 < k) : EReal ≃o EReal where
  toFun x := ↑k * x
  invFun y := ↑k⁻¹ * y
  left_inv x := by simp [← mul_assoc, ← EReal.coe_mul, hk.ne']
  right_inv y := by simp [← mul_assoc, ← EReal.coe_mul, hk.ne']
  map_rel_iff' {x y} := by
    change ↑k * x ≤ ↑k * y ↔ _
    refine ⟨fun h => ?_, fun h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hk.le)⟩
    simpa [← mul_assoc, ← EReal.coe_mul, hk.ne'] using
      mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr hk.le))

lemma er_eq (hk : 0 < k) (x : EReal) : er hk x = ↑k * x := rfl

variable [JTheory.{u}] (hk : 0 < k) {M : V → LMS C}
  (r : ∀ v, Resize (S := S.L v) 0 k (M v))

def hr : Height S.G n M (fun v => sr S (r v)) where
  d x := ↑k * S.ht.d x
  top _ := 0
  ne_top x := by
    have hu : ↑k * S.ht.d x ≤ (0 : EReal) := by
      simpa using mul_le_mul_of_nonneg_left (S.neutral.nonpos x) (EReal.coe_nonneg.mpr hk.le)
    exact (hu.trans_lt (by simp)).ne
  d_zero A := by rw [S.ht.d_zero, mul_zero]
  d_shift x t := by simp [S.ht.d_shift, S.neutral.top_zero]
  d_dilate x t ht := by rw [S.ht.d_dilate x ht, mul_left_comm]
  usc A := (er hk).continuous.comp_upperSemicontinuous (S.ht.usc A) (er hk).monotone
  ref_supermod {A} s z := by
    let w v := (r v).inv (z v)
    have he (x : S.G A) :
        ↑k * S.ht.d x + ↑(∑ v ∈ s, n v * (sr S (r v)).J x (z v)) =
          ↑k * S.ht.adj s w x := by
      unfold Height.adj
      rw [distrib hk, ← EReal.coe_mul, Finset.mul_sum]
      simp_rw [sr_J, ← mul_left_comm k]
      rfl
    intro x y
    simp only [he, ← distrib hk]
    exact (er hk).monotone (S.ht.adj_supermod ..)
  d_act e x := by rw [S.ht.d_act]
  d_sum {A B} h x y := by
    rw [mul_left_comm, S.ht.d_sum, distrib hk, mul_left_comm (↑A.dim : EReal),
      mul_left_comm (↑B.dim : EReal)]
  top_mul _ _ := by simp
  le_d_mul x y := by
    simp only [mul_zero, add_zero, EReal.coe_zero]
    rw [← distrib hk]
    apply (er hk).monotone
    simpa [S.neutral.top_zero] using S.ht.le_d_mul x y

lemma d_eq (x : S.G A) : (hr S hk r).d x = ↑k * S.ht.d x := rfl

lemma neutral : (hr S hk r).Neutral where
  nonpos x := by
    rw [d_eq]
    simpa using mul_le_mul_of_nonneg_left (S.neutral.nonpos x) (EReal.coe_nonneg.mpr hk.le)
  top_zero _ := rfl

lemma rect_hr (h : S.ht.Rect) : (hr S hk r).Rect := by
  intro A B x y hx hy
  rw [d_eq, d_eq, d_eq, mul_left_comm, mul_left_comm (↑(rk x) : EReal), ← distrib hk]
  exact (er hk).monotone (h hx hy)

lemma exact_hr (h : S.ht.Exact) : (hr S hk r).Exact where
  d_mul x y := by
    simp [d_eq, (neutral S hk r).top_zero, h.d_mul, S.neutral.top_zero, distrib hk]

lemma regular_hr [HaveHeight.{u,v}] (h : S.ht.Regular) : (hr S hk r).Regular := by
  obtain ⟨W⟩ := h ∅
  have hb {A} (x : S.G A) (z : ∀ v, M v A) :
      (hr S hk r).adjBar ∅ z x = ↑k * S.ht.adjBar ∅ (fun _ => 0) x := by
    simp [Height.adjBar, Height.adjTop, d_eq, S.neutral.top_zero, (neutral S hk r).top_zero]
  refine HaveHeight.of_empty _ ⟨fun _ x b c => W.cert (fun _ => 0) x (b / k) (c / k),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro A z x b lt
    rw [hb] at lt
    obtain ⟨c,hc,hw⟩ := W.get (fun _ => 0) x (b := b / k) (by
      apply (er hk).lt_iff_lt.mp
      simp only [er_eq]
      rwa [← EReal.coe_mul, mul_div_cancel₀ _ hk.ne'])
    refine ⟨k*c, mul_nonneg hk.le hc, ?_⟩
    rwa [mul_div_cancel_left₀ _ hk.ne']
  · intro A z x b c hw y hy
    rw [hb]
    refine ((er hk).monotone (W.bound hw y hy)).trans_eq ?_
    rw [er_eq]
    rw [← EReal.coe_mul, mul_add, mul_div_cancel₀ _ hk.ne',
      ← mul_assoc, mul_div_cancel₀ _ hk.ne']
  · intro A B z x b c hw e
    simpa only [LMS.act_zero] using W.act hw e
  · intro A z x b c hw
    simpa only [LMS.mul_zero_zero, mul_div_assoc] using W.double hw
  · intro A z x b c hw t ht
    rw [mul_div_assoc, div_right_comm c]
    exact W.scale hw ht

omit [JTheory.{u}] in
lemma swap {X Y : LMS C} (f : Resize (S := X) 0 k Y) (h : X.Swap) : Y.Swap := by
  have hc {A} (x : X A) : Y.Centered (f x) ↔ X.Centered x := by
    unfold LMS.Centered
    rw [← f.map_mul, f.dist_zero, f.dist_zero, Section.zero_apply, Section.zero_apply,
      mul_pow, mul_pow, mul_left_comm (2 : ℝ), mul_right_inj' (pow_ne_zero 2 f.pos.ne')]
  intro A B y
  obtain ⟨x,rfl⟩ := f.surjective y
  intro hx
  obtain ⟨p,q,hp,hq,le⟩ := h x ((hc x).mp hx)
  refine ⟨f p, f q, (hc p).mpr hp, (hc q).mpr hq, ?_⟩
  rw [← f.map_mul, ← f.map_mul, ← f.map_act, f.dist_eq, f.dist_eq]
  exact mul_le_mul_of_nonneg_left le f.pos.le

end Ruler

open Ruler in
public theorem ruler_of_resize.{u, v} [ResizeTheory.{u}] [JTheory.{u}] [HaveHeight.{u,v}] :
    HaveRuler.{u,v} where
  exists_ruler S k hk := by
    choose M hM using fun v => ResizeTheory.exists_resize (S := S.L v) 0 k hk
    let r v := (hM v).some
    refine ⟨⟨S.G, M, fun v => sr S (r v), hr S hk r,
        S.cone, S.pure, Ruler.neutral S hk r, S.pos⟩,
      ⟨⟨gr S hk, r, fun v _ x => (sr_apply S (r v) x).symm,
        ?_, fun v _ x z => sr_J_dilate S (r v) x z, rect_hr S hk r,
        exact_hr S hk r, regular_hr S hk r, ?_⟩⟩⟩
    · intro A x
      change (hr S hk r).d (dilate k x) = _
      rw [d_eq, S.ht.d_dilate _ hk.le, sq, EReal.coe_mul, mul_assoc]
    · intro h
      exact ⟨exact_hr S hk r h.exactHeight, regular_hr S hk r h.regular, h.gen,
        fun v => swap (r v) (h.loc v)⟩

end OAI.NumberTheory.Langlands.LMS.Stage

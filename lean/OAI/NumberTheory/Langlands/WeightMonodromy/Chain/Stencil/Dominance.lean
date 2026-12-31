module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Coupons

/-!
# Dominance cells

Coupon lanes each dominate all coupons (including the root) in
a cell: angular core, nearest radial stencil point, half the slit.
Ties are fine.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

namespace Stencil

variable {J : Job} (P : Stencil J)

/-- Nearest stencil point in radial core. -/
structure Cell (i : P.points) (r : ℝ) : Prop where
  core : r ∈ J.coreR
  best : ∀ j : P.points, |r-i.val| ≤ |r-j.val|

variable {s : Spot}

lemma dev_lat (hs : J.Fit s) (j : P.points) (r) :
    P.dev s j (s.q*r) = s.q * max 0 (|r-j.val| - P.d) := by
  rw [dev,← mul_sub,abs_mul,abs_of_pos hs.pos,mul_max_of_nonneg _ _ hs.pos.le,mul_zero,mul_sub]

lemma square_loss {x y : ℝ} (hxy : |x| ≤ |y|) (hx : |x| ≤ P.d / 2) :
    P.M * max 0 (|y| - P.d) ≤ P.L * (y^2 - x^2) := by
  have le : x^2 ≤ y^2 := sq_le_sq.mpr hxy
  rcases le_total |y| P.d with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
    exact mul_nonneg P.Lpos.le (sub_nonneg.mpr le)
  rw [max_eq_right (sub_nonneg.mpr h)]
  apply (mul_le_mul_of_nonneg_right P.steep (sub_nonneg.mpr h)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ P.Lpos.le
  have e : x^2 ≤ P.d^2 :=
    sq_le_sq.mpr (by rw [abs_of_pos P.dpos]; linarith [P.dpos])

  linarith only [e,mul_le_mul_of_nonneg_right h (abs_nonneg y),sq_abs y]

variable {P} {i : P.points} {r : ℝ}

namespace Cell

variable (h : P.Cell i r)
include h

lemma one : 1 ≤ r := (J.coreR_sub h.core).1

lemma close : |r-i.val| ≤ P.d / 2 :=
  let ⟨_,e⟩ := P.net _ h.core
  (h.best _).trans e

lemma ray_le (hs : J.Fit s) (j : P.points) :
    P.ray s j (s.q*r) ≤ P.line s i (s.q*r) := by
  rw [ray,P.dev_lat hs j,line,line]
  linarith only [mul_le_mul_of_nonneg_left (P.square_loss (h.best j) h.close) hs.pos.le]

lemma line_big (hs : J.Fit s) :
    2 * J.E * r ≤ P.line s i (s.q*r) := by
  have d : r / 2 ≤ 2*r - i.val := by
    linarith only [(abs_le.mp h.close).1,P.dle,h.one]
  have w : 4 * J.E ≤ P.L * i.val * s.q := by
    linarith only [P.budget hs, mul_le_mul_of_nonneg_right
      (P.small.trans (le_mul_of_one_le_right P.Lpos.le (P.one i))) hs.pos.le,J.Epos]
  rw [line]
  linarith only [mul_le_mul w d (by linarith only [h.one])
    (mul_nonneg (mul_nonneg P.Lpos.le (P.pos i).le) hs.pos.le)]

lemma fee_big (hs : J.Fit s) : J.E ≤ P.line s i (s.q*r) :=
  ((le_mul_of_one_le_left J.Epos.le (by norm_num : (1:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) J.Epos.le) h.one)).trans
      (h.line_big hs)

lemma G_le (hs : J.Fit s) : P.G s 0 (s.q*r) ≤ P.line s i (s.q*r) := by
  apply max_le
  · rw [low,mul_div_cancel_left₀ _ hs.pos.ne']
    linarith only [h.line_big hs,J.Epos]
  · apply P.env_le (J.Epos.le.trans (h.fee_big hs))
    intro j
    simpa using h.ray_le hs j

end Cell

namespace Rig

variable (g : Rig P)

def signs (k : Bool) : Set ℝ := if k then Ioi 0 else Iio 0

lemma pp {z k} (hk : g.u z ∈ signs k) :
    (if k then g.h z else 0) = (g.h z)⁺ := by
  cases k
  · change g.h z / g.scale < 0 at hk
    rw [div_lt_iff₀ g.scale_pos,zero_mul] at hk
    simp [posPart_of_nonpos hk.le]
  · change 0 < g.h z / g.scale at hk
    simp [posPart_of_nonneg ((div_pos_iff_of_pos_right g.scale_pos).mp hk).le]

/-- Key coupon wins in its lane. -/
lemma dominates {z : Space} {a : Angle} {l : P.Lane} (hs : J.Leaf s)
    (h : P.Cell l.1 r) (ha : a ∈ J.core s)
    (hz : z.snd = (s.q*r) • dir a)
    (hsmall : |g.u z| ≤ D z.snd) (hk : g.u z ∈ signs l.2) :
    max g.root (g.poly s z) ≤ aff (g.key s l) z := by
  have hf : a.1 = J.face := ha.1
  have harc := face_subset_arc _ (hs.sec.subset (J.core_sub s ha))
  have rr := mul_nonneg hs.toFit.pos.le (zero_le_one.trans h.one)
  have d : D z.snd = s.q*r := by rw [hz]; exact D_ray harc rr
  have x : J.x z.snd = s.q*r := by
    rw [hz,Job.x,← hf,proj_smul,proj_dir,mul_one]
  have w : J.w z.snd = (s.q*r)*a.2 := by
    rw [hz,Job.w,← hf,proj_smul,proj_next_dir]
  rw [d] at hsmall
  have fee : aff (g.key s l) z = g.common z + g.a * P.line s l.1 (s.q*r) := by
    rw [aff_key,x,g.pp hk,common,d]
  rw [fee]
  apply max_le

  · apply (mul_le_mul_of_nonneg_left (h.fee_big hs.toFit) g.apos.le).trans
    exact le_add_of_nonneg_left (add_nonneg (posPart_nonneg _) (mul_nonneg g.tpos.le (D_nonneg _)))
  apply max_le
  · apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ g.apos.le
    apply P.env_le (J.Epos.le.trans (h.fee_big hs.toFit))
    intro j
    rw [x,w]
    exact (P.bar_le_ray hs.toFit le_rfl (mem_arc.mp harc)
      (J.t.mem_zone.mp ha).2 hsmall j).trans (h.ray_le hs.toFit j)
  · have zero : J.rear g.R s z.snd = 0 := by
      rw [hz,Body.smul _ _ rr,J.rear_inside g.rear ha,mul_zero]
    rw [ambient,g.body_apply,zero,mul_zero,add_zero,common,d,← add_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.G_le hs.toFit) g.apos.le)

end Rig

/-- Negative log of core. -/
def slabCore (J : Job) :=
  Icc (-(J.W - 2*J.margin)) (-(2*J.margin))

lemma slabCore_mem (J : Job) (y) :
    y ∈ slabCore J ↔ Real.exp (-y) ∈ J.coreR := by
  simp only [slabCore,Job.coreR,mem_Icc,Real.exp_le_exp]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

lemma slabCore_mass (J : Job) :
    (1-J.ε)*J.W ≤ volume.real (slabCore J) := by
  rw [slabCore,Measure.real,Real.volume_Icc]
  rw [ENNReal.toReal_ofReal']
  apply le_max_of_le_left
  unfold Job.margin
  linarith only [mul_pos J.εpos J.Wpos]

variable (P)

def tileRaw (i : P.points) := slabCore J ∩
  (⋂ j : P.points, {y | |Real.exp (-y) - i.val| ≤ |Real.exp (-y) - j.val|})

def tile (i : P.points) := P.tileRaw i \ (⋃ j, ⋃ _ : j < i, P.tileRaw j)

def length (i : P.points) := volume.real (P.tile i)

lemma tile_cell (i y) (hy : y ∈ P.tile i) : P.Cell i (Real.exp (-y)) where
  core := (slabCore_mem ..).mp hy.1.1
  best j := mem_iInter.mp hy.1.2 j

lemma tile_meas (i) : MeasurableSet (P.tile i) := by
  have m (j) : MeasurableSet (P.tileRaw j) :=
    measurableSet_Icc.inter (.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop))
  exact (m i).diff (.iUnion fun j => .iUnion fun _ => m j)

lemma tile_fin (i) : volume (P.tile i) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (show P.tile i ⊆ slabCore J from fun _ h => h.1.1))
    measure_Icc_lt_top).ne

lemma tile_unique {i j y} (hi : y ∈ P.tile i) (hj : y ∈ P.tile j) : i = j :=
  le_antisymm
    (le_of_not_gt fun l => hi.2 (mem_iUnion₂.mpr ⟨j,l,hj.1⟩))
    (le_of_not_gt fun l => hj.2 (mem_iUnion₂.mpr ⟨i,l,hi.1⟩))

lemma tile_cover : slabCore J = ⋃ i ∈ Finset.univ, P.tile i := by
  ext y
  rw [mem_iUnion₂]
  constructor
  · intro hy
    let I := { i // y ∈ P.tileRaw i }
    obtain ⟨i,h⟩ := Finite.exists_min (fun i : P.points => |Real.exp (-y) - i.val|)
    have : Nonempty I := ⟨⟨i,hy, mem_iInter.mpr h⟩⟩
    obtain ⟨j,m⟩ := Finite.exists_min (fun j : I => j.val)
    refine ⟨j.val,Finset.mem_univ _,j.property, fun h => ?_⟩
    obtain ⟨k,e,hk⟩ := mem_iUnion₂.mp h
    exact e.not_ge (m ⟨k,hk⟩)
  · rintro ⟨i,_,h⟩; exact h.1.1

lemma length_nonneg (i) : 0 ≤ P.length i := measureReal_nonneg

lemma length_sum : (1-J.ε)*J.W ≤ ∑ i, P.length i := by
  apply (slabCore_mass J).trans
  rw [P.tile_cover,measureReal_biUnion_finset _ _ _]
  · exact le_rfl
  · exact fun i _ j _ e => Set.disjoint_left.mpr (fun _ hi hj => e (P.tile_unique hi hj))
  · exact fun i _ => P.tile_meas i
  · exact fun i _ => P.tile_fin i

/-- Nominal area per lane. -/
def quota (l : P.Lane) := area * (J.V * P.length l.1)

lemma quota_nonneg (l) : 0 ≤ P.quota l :=
  mul_nonneg area_pos.le (mul_nonneg J.Vpos.le (P.length_nonneg _))

lemma quota_sum :
    2 * (1-J.ε) * (area * J.area) ≤ ∑ l, P.quota l := by
  have c := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left P.length_sum J.Vpos.le) area_pos.le
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, quota, Finset.sum_add_distrib, ← Finset.mul_sum, Job.area]
  linarith only [c]

end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain

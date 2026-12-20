module
public import OAI.NumberTheory.RankCircuits.Flags.Planes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Pt

variable (X Y Z W : V.Pt)

theorem d_shift_sq (a : g.R) :
    (X.shift a).d Y ^ 2 = X.d Y ^ 2 + 2*a*(X.tr-Y.tr) + a^2 * V.mass := by
  flat X Y
  cash

@[simp] theorem d_shift_shift (a : g.R) : (X.shift a).d (Y.shift a) = X.d Y := by
  apply (sq_eq_sq₀ (d_nonneg ..) (d_nonneg ..)).mp
  flat X Y; cash

@[simp] theorem d_smul (t : g.R) : (t • X).d (t • Y) = max t 0 * X.d Y := by
  apply (sq_eq_sq₀ (d_nonneg ..) (mul_nonneg (le_max_right ..) (d_nonneg ..))).mp
  rw [mul_pow]
  flat X Y; cash

@[simp] theorem norm_smul (t : g.R) : (t • X).norm = max t 0 * X.norm := by
  simpa using X.d_smul 0 t

theorem norm_add_sq :
    (X+Y).norm ^ 2 = X.norm ^ 2 + Y.norm ^ 2 + 2 * X.pair Y := by
  flat X Y; cash

theorem pair_superadd_right :
    X.pair Y + X.pair Z ≤ X.pair (Y+Z) := by
  simpa only [pair_comm] using Y.pair_superadd Z X

theorem d_add_sq :
    (X+Z).d (Y+W) ^ 2 ≤ X.d Y ^ 2 + Z.d W ^ 2 +
      2 * (X.pair Z + Y.pair W - X.pair W - Y.pair Z) := by
  simp only [d_sq,norm_add_sq]
  cash [X.pair_superadd Z (Y+W), X.pair_superadd_right Y W,
    Z.pair_superadd_right Y W, Y.pair_comm Z]

/-- Cauchy-Schwarz for the quasibilinear difference pairing. -/
theorem pair_diff_cs :
    X.pair Z + Y.pair W - X.pair W - Y.pair Z ≤ X.d Y * Z.d W := by
  rcases (X.d_nonneg Y).eq_or_lt with h|h
  · rw [(d_eq_zero ..).mp h.symm,d_self]; cash
  rcases (Z.d_nonneg W).eq_or_lt with k|k
  · rw [(d_eq_zero ..).mp k.symm,d_self]; cash
  have f := (sq_nonneg _).trans
    (d_add_sq (Z.d W • X) (Z.d W • Y) (X.d Y • W) (X.d Y • Z))
  simp only [d_smul,pair_smul,smul_pair,max_eq_left h.le,max_eq_left k.le,W.d_comm Z] at f
  cash [X.d Y * Z.d W]

theorem d_quad :
    X.d W ^ 2 + Y.d Z ^ 2 ≤ X.d Z ^ 2 + Y.d W ^ 2 + 2 * X.d Y * Z.d W := by
  simp only [d_sq]
  cash [X.pair_diff_cs Y Z W]

theorem d_triangle : X.d Z ≤ X.d Y + Y.d Z := by
  cash [X.d_quad Y Y Z]

theorem d_add : (X+Z).d (Y+W) ≤ X.d Y + Z.d W := by
  cash [X.d_add_sq Y Z W, X.pair_diff_cs Y Z W]

theorem abs_pair_diff :
    |X.pair Z + Y.pair W - X.pair W - Y.pair Z| ≤ X.d Y * Z.d W := by
  have h := X.pair_diff_cs Y W Z
  rw [W.d_comm Z] at h
  cash [X.pair_diff_cs Y Z W]

theorem abs_pair_sub :
    |X.pair Z - Y.pair Z| ≤ X.d Y * Z.norm := by
  simpa using X.abs_pair_diff Y Z 0

theorem abs_pair :
    |X.pair Y| ≤ X.norm * Y.norm := by simpa using X.abs_pair_sub 0 Y

theorem abs_tr_sub :
    |X.tr - Y.tr| ≤ X.d Y * V.mass.sqrt := by
  have h : (V.const 1).norm = V.mass.sqrt := by
    apply (sq_eq_sq₀ (norm_nonneg ..) V.mass.sqrt_props.1).mp
    rw [V.mass.sqrt_props.2,max_eq_left V.mass_nonneg]
    flat X; cash
  simpa [h] using X.abs_pair_sub Y (V.const 1)

theorem abs_d_sub : |X.d Z - Y.d Z| ≤ X.d Y := by
  cash [X.d_triangle Y Z,Y.d_triangle X Z,Y.d_comm X]

theorem abs_d_sub_pair :
    |X.d Z - Y.d W| ≤ X.d Y + Z.d W := by
  cash [X.abs_d_sub Y Z,Z.abs_d_sub W Y,Y.d_comm Z,Y.d_comm W]

theorem abs_norm_sub : |X.norm - Y.norm| ≤ X.d Y := X.abs_d_sub Y 0

theorem d_le : X.d Y ≤ X.norm + Y.norm := by simpa using X.d_triangle 0 Y

theorem norm_add : (X+Y).norm ≤ X.norm + Y.norm := by simpa using X.d_add 0 Y 0

theorem d_add_right : (X+Z).d (Y+Z) ≤ X.d Y := by simpa using X.d_add Y Z Z

section
variable {t : g.R} (h : 0 ≤ t) (k : t ≤ 1)
include h k

theorem pair_seg :
    (1-t)*X.pair Z + t*Y.pair Z ≤ (X.seg Y t).pair Z := by
  rw [seg_eq X Y h k]
  simpa [max_eq_left h,max_eq_left (sub_nonneg.mpr k)] using
    pair_superadd ((1-t) • X) (t • Y) Z

theorem norm_seg_sq :
    (X.seg Y t).norm ^ 2 = (1-t)*X.norm ^ 2 + t*Y.norm ^ 2 - t*(1-t)*X.d Y ^ 2 := by
  flat X Y
  rw [max_eq_left h,min_eq_left k]
  cash

/-- The CAT(0) squared distance inequality. -/
theorem d_seg_sq :
    (X.seg Y t).d Z ^ 2 ≤ (1-t)*X.d Z ^ 2 + t*Y.d Z ^ 2 - t*(1-t)*X.d Y ^ 2 := by
  rw [d_sq,norm_seg_sq _ _ h k,d_sq X Z,d_sq Y Z]
  cash [X.pair_seg Y Z h k]

theorem d_seg_diag :
    (X.seg Y t).d (Z.seg W t) ≤ (1-t)*X.d Z + t*Y.d W := by
  rw [seg_eq _ _ h k,seg_eq _ _ h k]
  exact (d_add ..).trans (by simp [max_eq_left h,max_eq_left (sub_nonneg.mpr k)])

theorem d_seg :
    (X.seg Y t).d Z ≤ (1-t)*X.d Z + t*Y.d Z := by simpa using X.d_seg_diag Y Z Z h k

theorem d_seg_same {s : g.R} (p : 0 ≤ s) (q : s ≤ 1) :
    (X.seg Y t).d (X.seg Y s) = |t-s| * X.d Y := by
  apply (sq_eq_sq₀ (d_nonneg ..) (by cash)).mp
  rw [mul_pow,sq_abs]
  flat X Y
  rw [max_eq_left h,min_eq_left k,max_eq_left p,min_eq_left q]
  cash

theorem d_seg_start : (X.seg Y t).d X = t * X.d Y := by
  simpa [abs_of_nonneg h] using X.d_seg_same Y h k (s := 0) le_rfl zero_le_one

theorem d_seg_end : (X.seg Y t).d Y = (1-t) * X.d Y := by
  rw [seg_comm,Y.d_seg_start X (by cash) (by cash),Y.d_comm X]

/-- Joint convexity with a length defect. -/
theorem d_seg_diag_sq_gap :
    (X.seg Y t).d (Z.seg W t) ^ 2 ≤
      (1-t)*X.d Z ^ 2 + t*Y.d W ^ 2 - t*(1-t)*(X.d Y - Z.d W)^2 := by
  have f :=
    X.d_seg_sq Y (Z.seg W t) h k
  have f₁ := mul_le_mul_of_nonneg_left (Z.d_seg_sq W X h k) (sub_nonneg.mpr k)
  have f₂ := mul_le_mul_of_nonneg_left (Z.d_seg_sq W Y h k) h
  have f₃ := mul_le_mul_of_nonneg_left (X.d_quad Y Z W) (mul_nonneg h (sub_nonneg.mpr k))
  simp only [d_comm] at f f₁ f₂ f₃ ⊢
  cash (expand := 15) (tier := 0)

theorem d_seg_diag_sq :
    (X.seg Y t).d (Z.seg W t) ^ 2 ≤ (1-t)*X.d Z ^ 2 + t*Y.d W ^ 2 :=
  (d_seg_diag_sq_gap X Y Z W h k).trans
    (sub_le_self _ (mul_nonneg (mul_nonneg h (sub_nonneg.mpr k)) (sq_nonneg _)))

end

theorem d_sort :
    (X ⊓ Y).d (Z ⊓ W) ^ 2 + (X ⊔ Y).d (Z ⊔ W) ^ 2 ≤ X.d Z ^ 2 + Y.d W ^ 2 := by
  have aux (U U' : V.Pt) :
      (U ⊓ U').norm ^ 2 + (U ⊔ U').norm ^ 2 = U.norm ^ 2 + U'.norm ^ 2 := by
    flat U U' with x y
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,add_comm]
  simp only [d_sq]
  cash [aux X Y,aux Z W,pair_sort X Z Y W]

theorem d_sup : (X ⊔ Z).d (Y ⊔ Z) ≤ X.d Y := by
  have h := d_sort X Z Y Z
  rw [d_self] at h
  cash

theorem d_inf : (X ⊓ Z).d (Y ⊓ Z) ≤ X.d Y := by
  have h := d_sort X Z Y Z
  rw [d_self] at h
  cash

theorem d_clip (a : g.R) : (X.clip a).d (Y.clip a) ≤ X.d Y :=
  (d_inf ..).trans (d_sup ..)

end Pt
end OAI.NumberTheory.RankCircuits.Arena

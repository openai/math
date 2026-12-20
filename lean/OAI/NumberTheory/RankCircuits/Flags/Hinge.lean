module
public import OAI.NumberTheory.RankCircuits.Flags.Curvature

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Pt
variable (X Y Z W : V.Pt)

theorem owe_bound {a : g.R} (hx : X.shift a ≤ Z) (hy : Y ≤ Z) :
    X.owe Y a ≤ Z.tr - Y.tr :=
  sub_le_sub (tr_mono (sup_le hx hy)) le_rfl

/-- Directed positive part is bounded by distance to any common upper. -/
theorem tail_bound {a : g.R} (hx : X.shift a ≤ Z) (hy : Y ≤ Z) :
    X.tail Y a ≤ Z.d Y := by
  rw [tail_eq]
  simpa only [inf_eq_right.mpr (sup_le hx hy),
      inf_eq_left.mpr (le_sup_right : Y ≤ X.shift a ⊔ Y)]
    using Z.d_inf Y (X.shift a ⊔ Y)

theorem owe_add (a b : g.R) :
    (X+Z).owe (Y+W) (a+b) ≤ X.owe Y a + Z.owe W b := by
  refine ((X+Z).owe_bound _ ((X.shift a ⊔ Y) + (Z.shift b ⊔ W)) ?_
    (add_le_add_pt le_sup_right le_sup_right)).trans ?_
  · rw [show (X+Z).shift (a+b) = X.shift a + Z.shift b by flat X Z; cash]
    exact add_le_add_pt le_sup_left le_sup_left
  · rw [tr_add,tr_add,owe_eq,owe_eq]; cash

theorem tail_add (a b : g.R) :
    (X+Z).tail (Y+W) (a+b) ≤ X.tail Y a + Z.tail W b := by
  refine ((X+Z).tail_bound _ ((X.shift a ⊔ Y) + (Z.shift b ⊔ W)) ?_
    (add_le_add_pt le_sup_right le_sup_right)).trans (d_add ..)
  rw [show (X+Z).shift (a+b) = X.shift a + Z.shift b by flat X Z; cash]
  exact add_le_add_pt le_sup_left le_sup_left

theorem owe_smul (a : g.R) {t : g.R} (h : 0 ≤ t) :
    (t • X).owe (t • Y) (t*a) = t * X.owe Y a := by
  flat X Y with x y
  rw [max_eq_left h]
  cash [x-y+a]

theorem tail_smul (a : g.R) {t : g.R} (h : 0 ≤ t) :
    (t • X).tail (t • Y) (t*a) = t * X.tail Y a := by
  have e : (t • X).shift (t*a) ⊔ t • Y = t • (X.shift a ⊔ Y) := by
    flat X Y
    rw [max_eq_left h]; cash
  rw [tail_eq,tail_eq,e,d_smul,max_eq_left h]

theorem owe_seg_var (a b : g.R) {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) :
    (X.seg Z t).owe (Y.seg W t) ((1-t)*a+t*b) ≤ (1-t)*X.owe Y a + t*Z.owe W b := by
  rw [seg_eq _ _ h k,seg_eq _ _ h k,← owe_smul X Y a (sub_nonneg.mpr k),← owe_smul _ _ _ h]
  exact owe_add ..

theorem owe_seg (a : g.R) {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) :
    (X.seg Z t).owe (Y.seg W t) a ≤ (1-t)*X.owe Y a + t*Z.owe W a := by
  simpa only [show (1-t)*a+t*a=a by cash] using owe_seg_var X Y Z W a a h k


theorem tail_seg_var (a b : g.R) {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) :
    (X.seg Z t).tail (Y.seg W t) ((1-t)*a+t*b) ≤ (1-t)*X.tail Y a + t*Z.tail W b := by
  rw [seg_eq _ _ h k,seg_eq _ _ h k,← tail_smul X Y a (sub_nonneg.mpr k),← tail_smul _ _ _ h]
  exact tail_add ..

theorem tail_seg (a : g.R) {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) :
    (X.seg Z t).tail (Y.seg W t) a ≤ (1-t)*X.tail Y a + t*Z.tail W a := by
  simpa only [show (1-t)*a+t*a=a by cash] using tail_seg_var X Y Z W a a h k

theorem owe_sort (a : g.R) :
    (X ⊓ Y).owe (Z ⊓ W) a + (X ⊔ Y).owe (Z ⊔ W) a ≤ X.owe Z a + Y.owe W a := by
  have h₁ := (X ⊓ Y).owe_bound (Z ⊓ W) ((X.shift a ⊔ Z) ⊓ (Y.shift a ⊔ W)) (a := a)
    (le_inf ((shift_mono inf_le_left le_rfl).trans le_sup_left)
      ((shift_mono inf_le_right le_rfl).trans le_sup_left))
    (inf_le_inf le_sup_right le_sup_right)
  have h₂ := (X ⊔ Y).owe_bound (Z ⊔ W) ((X.shift a ⊔ Z) ⊔ (Y.shift a ⊔ W)) (a := a)
    (by rw [show (X ⊔ Y).shift a = X.shift a ⊔ Y.shift a by flat X Y; cash]
        exact sup_le_sup le_sup_left le_sup_left)
    (sup_le_sup le_sup_right le_sup_right)
  calc
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by
      rw [owe_eq,owe_eq]
      cash only [Z.tr_inf_add_tr_sup W,(X.shift a ⊔ Z).tr_inf_add_tr_sup (Y.shift a ⊔ W)]

theorem tail_sort (a : g.R) :
    (X ⊓ Y).tail (Z ⊓ W) a ^ 2 + (X ⊔ Y).tail (Z ⊔ W) a ^ 2 ≤
      X.tail Z a ^ 2 + Y.tail W a ^ 2 := by
  refine le_trans ?_ ((X.shift a ⊔ Z).d_sort (Y.shift a ⊔ W) Z W)
  exact add_le_add
    (pow_le_pow_left₀ (tail_nonneg ..) (tail_bound _ _ _
      (le_inf ((shift_mono inf_le_left le_rfl).trans le_sup_left)
        ((shift_mono inf_le_right le_rfl).trans le_sup_left))
      (inf_le_inf le_sup_right le_sup_right)) _)
    (pow_le_pow_left₀ (tail_nonneg ..) (tail_bound _ _ _
      (by rw [show (X ⊔ Y).shift a = X.shift a ⊔ Y.shift a by flat X Y; cash]
          exact sup_le_sup le_sup_left le_sup_left)
      (sup_le_sup le_sup_right le_sup_right)) _)

theorem owe_antitone (h : Y ≤ Z) (a : g.R) : X.owe Z a ≤ X.owe Y a := by
  rw [owe_eq,owe_eq]
  have u : X.shift a ⊔ Z ≤ (X.shift a ⊔ Y) ⊔ Z := sup_le_sup le_sup_left le_rfl
  cash [tr_mono u,tr_mono (show Y ≤ (X.shift a ⊔ Y) ⊓ Z from le_inf le_sup_right h),
    (X.shift a ⊔ Y).tr_inf_add_tr_sup Z]

theorem tail_antitone (h : Y ≤ Z) (a : g.R) : X.tail Z a ≤ X.tail Y a := by
  have d := (X.shift a ⊔ Y).d_sup Y Z
  rw [sup_eq_right.mpr h] at d
  exact le_trans (tail_bound _ _ _ (le_sup_left.trans le_sup_left) le_sup_right) d

theorem tail_shift (a b : g.R) : (X.shift b).tail Y a = X.tail Y (a+b) := by
  rw [add_comm,tail_eq,shift_shift,tail_eq]

@[simp] theorem tail_shift_shift (a b : g.R) :
    (X.shift b).tail (Y.shift b) a = X.tail Y a := by
  have e : (X.shift b).shift a ⊔ Y.shift b = (X.shift a ⊔ Y).shift b := by flat X Y; cash
  rw [tail_eq,e,d_shift_shift,tail_eq]

theorem owe_triangle (a b : g.R) :
    X.owe Z (a+b) ≤ X.owe Y a + Y.owe Z b := by
  rw [← owe_shift,← owe_shift_shift X Y a b]
  let U := Y.shift b ⊔ Z
  have t := (X.shift b).owe_antitone _ U le_sup_left a
  have h := (X.shift b).owe_bound Z ((X.shift b).shift a ⊔ U) le_sup_left
    (le_sup_right.trans le_sup_right)
  rw [owe_eq] at t
  change _ ≤ _ + (U.tr - Z.tr)
  cash

theorem tail_triangle (a b : g.R) :
    X.tail Z (a+b) ≤ X.tail Y a + Y.tail Z b := by
  rw [← tail_shift,← tail_shift_shift X Y a b]
  let U := Y.shift b ⊔ Z
  exact ((X.shift b).tail_bound Z ((X.shift b).shift a ⊔ U) le_sup_left
    (le_sup_right.trans le_sup_right)).trans
      ((d_triangle _ U Z).trans (add_le_add ((X.shift b).tail_antitone _ U le_sup_left a) le_rfl))

theorem owe_mono (h : X ≤ Z) (k : W ≤ Y) {a b : g.R} (m : a ≤ b) :
    X.owe Y a ≤ Z.owe W b :=
  (owe_antitone _ _ _ k a).trans
    (owe_bound _ _ _ ((shift_mono h m).trans le_sup_left) le_sup_right)


theorem tail_mono (h : X ≤ Z) (k : W ≤ Y) {a b : g.R} (m : a ≤ b) :
    X.tail Y a ≤ Z.tail W b :=
  (tail_antitone _ _ _ k a).trans
    (tail_bound _ _ _ ((shift_mono h m).trans le_sup_left) le_sup_right)

theorem d₁_triangle : X.d₁ Z ≤ X.d₁ Y + Y.d₁ Z := by
  unfold d₁
  have h := X.owe_triangle Y Z 0 0
  have k := Z.owe_triangle Y X 0 0
  simp only [add_zero] at h k
  cash

theorem d₁_sort :
    (X ⊓ Y).d₁ (Z ⊓ W) + (X ⊔ Y).d₁ (Z ⊔ W) ≤ X.d₁ Z + Y.d₁ W := by
  unfold d₁
  cash [X.owe_sort Y Z W 0,Z.owe_sort W X Y 0]

theorem d₁_add : (X+Z).d₁ (Y+W) ≤ X.d₁ Y + Z.d₁ W := by
  unfold d₁
  have h := X.owe_add Y Z W 0 0
  have k := Y.owe_add X W Z 0 0
  simp only [add_zero] at h k
  cash

theorem d₁_seg {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) :
    (X.seg Z t).d₁ (Y.seg W t) ≤ (1-t)*X.d₁ Y + t*Z.d₁ W := by
  unfold d₁
  cash [X.owe_seg Y Z W 0 h k,Y.owe_seg X W Z 0 h k]

theorem tail_le_d : X.tail Y 0 ≤ X.d Y := by
  have h := X.tail_sum Y 0
  rw [shift_zero] at h
  cash

theorem owe_le_d₁ : X.owe Y 0 ≤ X.d₁ Y := by unfold d₁; cash

theorem owe_le_tail (a : g.R) : X.owe Y a ≤ X.tail Y a * V.mass.sqrt :=
  (le_abs_self _).trans (abs_tr_sub ..)

theorem d₁_le_d : X.d₁ Y ≤ X.d Y * V.mass.sqrt := by
  have e : X.d Y = (X ⊔ Y).d (X ⊓ Y) := by
    apply (sq_eq_sq₀ (d_nonneg ..) (d_nonneg ..)).mp
    flat X Y with x y
    cash [x-y + (max x y - min x y),x-y - (max x y - min x y)]
  rw [e,show X.d₁ Y = (X ⊔ Y).tr - (X ⊓ Y).tr by flat X Y; cash]
  exact (le_abs_self _).trans (abs_tr_sub ..)

theorem abs_tr_sub_le_d₁ : |X.tr - Y.tr| ≤ X.d₁ Y :=
  abs_le.mpr ⟨by flat X Y; cash, by flat X Y; cash⟩

theorem owe_lipschitz_one_side (a : g.R) :
    X.owe Y a ≤ Z.owe W a + (X.owe Z 0 + W.owe Y 0) := by
  have h := X.owe_triangle Z Y 0 a
  have k := Z.owe_triangle W Y a 0
  simp only [add_zero,zero_add] at h k
  cash

theorem abs_owe_sub (a : g.R) :
    |X.owe Y a - Z.owe W a| ≤ X.d₁ Z + Y.d₁ W := by
  cash [X.owe_lipschitz_one_side Y Z W a, Z.owe_lipschitz_one_side W X Y a,
    X.owe_le_d₁ Z, Z.owe_le_d₁ X,X.d₁_comm Z,
    W.owe_le_d₁ Y, Y.owe_le_d₁ W,Y.d₁_comm W]

theorem tail_lipschitz_one_side (a : g.R) :
    X.tail Y a ≤ Z.tail W a + (X.tail Z 0 + W.tail Y 0) := by
  have h := X.tail_triangle Z Y 0 a
  have k := Z.tail_triangle W Y a 0
  simp only [add_zero,zero_add] at h k
  cash

theorem abs_tail_sub (a : g.R) :
    |X.tail Y a - Z.tail W a| ≤ X.d Z + Y.d W := by
  cash [X.tail_lipschitz_one_side Y Z W a, Z.tail_lipschitz_one_side W X Y a,
    X.tail_le_d Z, Z.tail_le_d X,X.d_comm Z,
    W.tail_le_d Y, Y.tail_le_d W,Y.d_comm W]

theorem owe_sup {a : g.R} (ha : a ≤ 0) :
    (X ⊔ Z).owe (Y ⊔ Z) a ≤ X.owe Y a := by
  have e : Z.owe Z a = 0 := by rw [owe_eq_zero]; flat Z; cash
  have h := X.owe_sort Z Y Z a
  rw [e] at h
  cash

theorem owe_inf {a : g.R} (ha : a ≤ 0) :
    (X ⊓ Z).owe (Y ⊓ Z) a ≤ X.owe Y a := by
  have e : Z.owe Z a = 0 := by rw [owe_eq_zero]; flat Z; cash
  have h := X.owe_sort Z Y Z a
  rw [e] at h
  cash

theorem owe_clip (b : g.R) {a : g.R} (ha : a ≤ 0) :
    (X.clip b).owe (Y.clip b) a ≤ X.owe Y a :=
  (owe_inf _ _ _ ha).trans (owe_sup _ _ _ ha)


theorem tail_sup {a : g.R} (ha : a ≤ 0) :
    (X ⊔ Z).tail (Y ⊔ Z) a ≤ X.tail Y a := by
  have e : Z.tail Z a = 0 := by rw [tail_eq_zero]; flat Z; cash
  have h := X.tail_sort Z Y Z a
  rw [e] at h
  cash

theorem tail_inf {a : g.R} (ha : a ≤ 0) :
    (X ⊓ Z).tail (Y ⊓ Z) a ≤ X.tail Y a := by
  have e : Z.tail Z a = 0 := by rw [tail_eq_zero]; flat Z; cash
  have h := X.tail_sort Z Y Z a
  rw [e] at h
  cash

theorem tail_clip (b : g.R) {a : g.R} (ha : a ≤ 0) :
    (X.clip b).tail (Y.clip b) a ≤ X.tail Y a :=
  (tail_inf _ _ _ ha).trans (tail_sup _ _ _ ha)

theorem d₁_clip (b : g.R) : (X.clip b).d₁ (Y.clip b) ≤ X.d₁ Y :=
  add_le_add (X.owe_clip Y b le_rfl) (Y.owe_clip X b le_rfl)

end Pt
end OAI.NumberTheory.RankCircuits.Arena

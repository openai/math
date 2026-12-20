/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Pair

/-!
# Raw cone algebra and Lipschitz bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth Tally
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable (X Y : V.Flag) {a b : ℝˢ} {ma : G.Mod a} {mb : G.Mod b}

theorem plus_comm : X + Y = Y + X := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.add y).eq_iff (y.add x)]
  intro i _; simp [add_comm]

@[simp] theorem zero_plus : (0 : V.Flag) + X = X := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(F.zero.add x).eq_iff (x)]
  intro i _; simp

@[simp] theorem plus_const : X + (V.const a ma) = X.shift a ma := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.add (F.const a ma)).eq_iff (x.shift a ma)]
  intro i _; simp

@[simp] theorem shift_zero : X.shift 0 = X := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.shift 0).eq_iff (x)]
  intro i _; simp

@[simp] theorem zero_shift : (0 : V.Flag).shift a ma = V.const a ma := by
  obtain ⟨F,x,_⟩ := (0 : V.Flag).ordered_frame
  rw [(F.zero.shift a ma).eq_iff (F.const a ma)]
  intro i _; simp

@[simp] theorem const_shift : (V.const a ma).shift b mb = V.const (a+b) (ma.add mb) := by
  obtain ⟨F,x,_⟩ := (0 : V.Flag).ordered_frame
  rw [((F.const a ma).shift b mb).eq_iff (F.const (a+b) (ma.add mb))]
  intro i _; simp

@[simp] theorem shift_shift : (X.shift a ma).shift b mb = X.shift (a+b) (ma.add mb) := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [((x.shift a ma).shift b mb).eq_iff (x.shift (a+b) (ma.add mb))]
  intro i _; simp [add_assoc]

theorem shift_add : (X.shift a ma) + Y = (X + Y).shift a ma := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [((x.shift a ma).add y).eq_iff ((x.add y).shift a ma)]
  intro i _; simp; ring

@[simp] theorem scale_one : X.scale 1 = X := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.scale 1).eq_iff (x)]
  intro i _; simp

@[simp] theorem scale_zero : X.scale 0 = (0 : V.Flag) := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.scale 0).eq_iff (F.zero)]
  intro i _; simp

@[simp] theorem zero_scale : (0 : V.Flag).scale a ma = (0 : V.Flag) := by
  obtain ⟨F,x,_⟩ := (0 : V.Flag).ordered_frame
  rw [(F.zero.scale a ma).eq_iff (F.zero)]
  intro i _; simp

@[simp] theorem const_scale :
    (V.const b mb).scale a ma = V.const (max a 0 * b) ((ma.max G.mod_zero).mul mb) := by
  obtain ⟨F,x,_⟩ := (0 : V.Flag).ordered_frame
  rw [((F.const b mb).scale a ma).eq_iff (F.const (max a 0 * b) ((ma.max G.mod_zero).mul mb))]
  intro i _; simp

theorem scale_add : (X + Y).scale a ma = (X.scale a ma) + (Y.scale a ma) := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [((x.add y).scale a ma).eq_iff ((x.scale a ma).add (y.scale a ma))]
  intro i _; simp [mul_add]

@[simp] theorem seg_zero : X.seg Y 0 = X := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.seg y 0).eq_iff (x)]
  intro i _; simp

@[simp] theorem seg_one : X.seg Y 1 = Y := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.seg y 1).eq_iff (y)]
  intro i _; simp

@[simp] theorem seg_self (t) : X.seg X t = X := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.seg x t).eq_iff (x)]
  intro i _; simp; ring

theorem seg_comm (t) : X.seg Y t = Y.seg X (1-t) := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [(x.seg y t).eq_iff (y.seg x (1-t))]
  intro i _; simp; rw [show min (max (1-t) 0) 1 = 1 - min (max t 0) 1 by trop]; ring

theorem sup_scale : (X ⊔ Y).scale a ma = (X.scale a ma) ⊔ (Y.scale a ma) := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [((x.sup y).scale a ma).eq_iff ((x.scale a ma).sup (y.scale a ma))]
  intro i _; simp; cash

theorem sup_shift : (X ⊔ Y).shift a ma = X.shift a ma ⊔ Y.shift a ma := by ext1; simp
theorem inf_shift : (X ⊓ Y).shift a ma = X.shift a ma ⊓ Y.shift a ma := by ext1; simp

@[simp] theorem over_scale : (X.scale a ma).over (Y.scale a ma) =
    max (G.res a) 0 * X.over Y := by rw [over_eq, ← sup_scale, tr_scale,tr_scale,over_eq,mul_sub]

@[simp] theorem over_shift : (X.shift a ma).over (Y.shift a ma) = X.over Y := by
  rw [over_eq,← sup_shift,tr_shift,tr_shift,over_eq]; ring

@[simp] theorem d₁_scale : (X.scale a ma).d₁ (Y.scale a ma) =
    max (G.res a) 0 * X.d₁ Y := by simp [d₁,mul_add]

@[simp] theorem d₁_shift : (X.shift a ma).d₁ (Y.shift a ma) = X.d₁ Y := by simp [d₁]

@[simp] theorem over_const : (V.const a ma).over (V.const b mb) =
    max (G.res a - G.res b) 0 * V.dim := by
  obtain ⟨F,_,_⟩ := (0 : V.Flag).ordered_frame
  rw [(F.const a ma).over (F.const b mb), ← F.sum_mass]
  focus_sum; intro; simp

@[simp] theorem d₁_const : (V.const a ma).d₁ (V.const b mb) =
    |G.res a - G.res b| * V.dim := by
  rw [d₁,over_const,over_const,← add_mul]; congr 1; trop

variable (Z T : V.Flag)

theorem over_add_add : (X+Z).over (Y+T) ≤ X.over Y + Z.over T := by
  have e := tr_mono (show ((X+Z) ⊔ (Y+T)) ≤ (X ⊔ Y) + (Z ⊔ T) from
    sup_le (add_mono le_sup_left le_sup_left) (add_mono le_sup_right le_sup_right))
  simp only [over_eq,tr_add]
  rw [tr_add] at e; linarith

theorem over_inf_inf : (X ⊓ Z).over (Y ⊓ T) ≤ X.over Y + Z.over T :=
  (le_add_of_nonneg_right (over_nonneg ..)).trans (over_sort ..)

theorem over_sup_sup : (X ⊔ Z).over (Y ⊔ T) ≤ X.over Y + Z.over T :=
  (le_add_of_nonneg_left (over_nonneg ..)).trans (over_sort ..)

theorem d₁_add_add : (X + Z).d₁ (Y + T) ≤ X.d₁ Y + Z.d₁ T := by
  unfold d₁; rw [add_add_add_comm (X.over Y)]
  exact add_le_add (over_add_add ..) (over_add_add ..)

theorem d₁_inf_inf : (X ⊓ Z).d₁ (Y ⊓ T) ≤ X.d₁ Y + Z.d₁ T := by
  unfold d₁; rw [add_add_add_comm (X.over Y)]
  exact add_le_add (over_inf_inf ..) (over_inf_inf ..)

theorem d₁_sup_sup : (X ⊔ Z).d₁ (Y ⊔ T) ≤ X.d₁ Y + Z.d₁ T := by
  unfold d₁; rw [add_add_add_comm (X.over Y)]
  exact add_le_add (over_sup_sup ..) (over_sup_sup ..)

variable {X Y} {c : ℝˢ}

theorem over_le_of_le_shift (h : X ≤ Y.shift a ma) :
    X.over Y ≤ max (G.res a) 0 * V.dim := by
  refine (over_mono_left h Y).trans ?_
  obtain ⟨F,y,_⟩ := Y.ordered_frame
  rw [(y.shift _ ma).over y, ← F.sum_mass]
  focus_sum; intro
  rw [Frame.Code.res_shift, add_sub_cancel_left]

theorem d₁_le_of_bracket (l : X.shift (-a) ma.neg ≤ Y)
    (r : Y ≤ X.shift a ma) :
    X.d₁ Y ≤ max (G.res a) 0 * V.dim := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [x.d₁ y, ← F.sum_mass]
  focus_sum
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|e
  · rw [← e]; simp
  apply mul_le_mul_of_nonneg_right _ e.le
  have p := ((x.shift _ ma.neg).le_iff y).mp l i e
  have q := (y.le_iff (x.shift _ ma)).mp r i e
  simp only [Frame.Code.val_shift] at p q
  simp only [Frame.Code.res_eq]; rtrop

theorem box.d₁_zero (hx : X.box c) (mc : G.Mod c := by score_mod) :
    X.d₁ 0 ≤ max (G.res c) 0 * V.dim := by
  obtain ⟨h,k⟩ := (within_iff _ _ _ mc.neg mc).mp hx
  rw [d₁_comm]
  exact d₁_le_of_bracket (ma := mc) (zero_shift.trans_le h) (k.trans_eq zero_shift.symm)

theorem abs_tr_sub_le : |Z.tr - T.tr| ≤ Z.d₁ T :=
  abs_sub_le_iff.mpr ⟨(Z.tr_sub_le_over T).trans (over_le_d₁ ..),
    (T.tr_sub_le_over Z).trans ((over_le_d₁ ..).trans_eq (d₁_comm ..))⟩

theorem box.pair_bound (hx : X.box c) (hy : Y.box c) (n : 0 ≤ c)
    (m : G.Mod c := by score_mod) :
    |X.pair Y| ≤ G.res c ^ 2 * V.dim := by
  have e := hy.pair_lip X 0 m
  rw [zero_pair,sub_zero] at e
  have k := hx.d₁_zero m
  have p : 0 ≤ G.res c := by rtrop
  rw [max_eq_left p] at k
  rw [sq,mul_assoc]; exact e.trans (mul_le_mul_of_nonneg_left k p)

/-- Varying a multiplier. -/
theorem box.d₁_scale_le (hx : X.box c) (mc : G.Mod c := by score_mod) :
    (X.scale a ma).d₁ (X.scale b mb) ≤
      |G.res a - G.res b| * G.res c * V.dim := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [(x.scale _ ma).d₁ (x.scale _ mb), ← F.sum_mass]
  focus_sum
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|e
  · rw [← e]; simp
  apply mul_le_mul_of_nonneg_right _ e.le
  rw [Frame.Code.res_scale,Frame.Code.res_scale, ← sub_mul,abs_mul]
  exact mul_le_mul (by trop) (by rw [Frame.Code.res_eq]; rtrop [(x.box_iff c).mp hx i e])
    (abs_nonneg _) (abs_nonneg _)

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

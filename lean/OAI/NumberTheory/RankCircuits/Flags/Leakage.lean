/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Cone
public import OAI.NumberTheory.RankCircuits.Flags.Lift
public import OAI.NumberTheory.RankCircuits.HX.Leak

/-!
# Trace and leakage

Raw lengths in the fine residue (no probability normalization).
`X.over Y`: directed (hinge) L¹ at zero shift.
`X.d₁ Y`: L¹.
`X.leak f Y`: leakage along f.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {W U : C.Obj} (X Y : V.Flag)

def tr := X.lift Sub.dim

@[legal] theorem legal_tr : Legal (@tr G κ C) := by unfold tr; legal
attribute [layer_integral] tr

def over := X.cross Y Sub.leak

def d₁ := X.over Y + Y.over X

def leak (X : V.Flag) (f : V ⟶ₕ W) (Y : W.Flag) :=
  X.cross Y fun x y => (f.image x).leak y

@[legal] theorem legal_over : Legal (@over G κ C) := by unfold over; legal
@[legal] theorem legal_d₁ : Legal (@d₁ G κ C) := by unfold d₁; legal
@[legal] theorem legal_leak : Legal (@leak G κ C) := by unfold leak; legal

attribute [layer_integral] d₁

def overDensity := X.crossDensity Y Sub.leak (by legal)

@[legal] theorem legal_overDensity : Legal (@overDensity G κ C) := by unfold overDensity; legal

@[layer_val] theorem overDensity_val (t) :
    X.overDensity Y t = (X.cut t).leak (Y.cut t) := by
  rw [overDensity,crossDensity_val,Sub.leak_self,sub_zero]

@[layer_integral] theorem over_layer : X.over Y = (X.overDensity Y).integral :=
  cross_layer ..

def leakDensity (X : V.Flag) (f : V ⟶ₕ W) (Y : W.Flag) :=
  X.crossDensity Y (fun x y => (f.image x).leak y) (by legal)

@[legal] theorem legal_leakDensity : Legal (@leakDensity G κ C) := by unfold leakDensity; legal

@[layer_val] theorem leakDensity_val (f : V ⟶ₕ W) (Z : W.Flag) (t) :
    X.leakDensity f Z t = (f.image (X.cut t)).leak (Z.cut t) := by
  rw [leakDensity,crossDensity_val,cut_zero,cut_zero]
  split <;> simp

@[layer_integral] theorem leak_layer (f : V ⟶ₕ W) (Z : W.Flag) :
    X.leak f Z = (X.leakDensity f Z).integral := cross_layer ..

@[simp] theorem tr_zero : (0 : V.Flag).tr = 0 := lift_zero _

@[simp] theorem tr_const (a ma) : (V.const a ma).tr = G.res a * V.dim := by
  rw [tr,lift_const ..]; simp

theorem tr_sort : (X ⊓ Y).tr + (X ⊔ Y).tr = X.tr + Y.tr := by
  layer t; rw [cut_inf,cut_sup]; linarith [Sub.dim_inf_add_sup (X.cut t) (Y.cut t)]

theorem over_eq : X.over Y = (X ⊔ Y).tr - Y.tr := by
  layer t; rw [cut_sup, Sub.leak_eq]; ring

theorem over_eq' : X.over Y = X.tr - (X ⊓ Y).tr := by
  rw [over_eq]; linarith [X.tr_sort Y]

theorem over_nonneg : 0 ≤ X.over Y := by layer t; exact Sub.leak_nonneg ..
theorem over_triangle (Z : V.Flag) : X.over Z ≤ X.over Y + Y.over Z :=
  by layer t; exact Sub.leak_triangle ..
@[simp] theorem over_self : X.over X = 0 := by layer t; simp

theorem d₁_nonneg : 0 ≤ X.d₁ Y := add_nonneg (over_nonneg ..) (over_nonneg ..)
theorem d₁_comm : X.d₁ Y = Y.d₁ X := add_comm ..
@[simp] theorem d₁_self : X.d₁ X = 0 := by simp [d₁]
theorem d₁_triangle (Z : V.Flag) : X.d₁ Z ≤ X.d₁ Y + Y.d₁ Z := by
  unfold d₁; linarith [X.over_triangle Y Z, Z.over_triangle Y X]
theorem over_le_d₁ : X.over Y ≤ X.d₁ Y := le_add_of_nonneg_right (over_nonneg ..)
theorem tr_sub_le_over : X.tr - Y.tr ≤ X.over Y := by
  rw [over_eq]
  layer t; rw [cut_sup]
  gcongr; exact Sub.dim_mono le_sup_left

variable {X Y}
theorem tr_mono (h : X ≤ Y) : X.tr ≤ Y.tr :=
  by layer t; exact sub_le_sub (Sub.dim_mono (h t)) le_rfl

theorem over_of_le (h : X ≤ Y) : X.over Y = 0 := by layer t; exact Sub.leak_eq_zero.mpr (h t)

theorem over_mono_left (h : X ≤ Y) (Z) : X.over Z ≤ Y.over Z :=
  by layer t; exact Sub.leak_mono_left (h t) _
theorem over_anti_right (Z : V.Flag) (h : X ≤ Y) : Z.over Y ≤ Z.over X :=
  by layer t; exact Sub.leak_anti_right _ (h t)

theorem d₁_of_le (h : X ≤ Y) : X.d₁ Y = Y.tr - X.tr := by
  rw [d₁,over_of_le h, zero_add, over_eq, sup_eq_left.mpr h]

/-! ## Cut estimates -/

theorem dim_sort (x y z w : V.Sub) :
    (x ⊓ y).dim + (z ⊓ w).dim ≤
      (x ⊓ z ⊓ (y ⊓ w)).dim + ((x ⊔ z) ⊓ (y ⊔ w)).dim := by
  rw [← Sub.dim_inf_add_sup, inf_inf_inf_comm]
  exact add_le_add le_rfl (Sub.dim_mono (sup_le (inf_le_inf le_sup_left le_sup_left)
    (inf_le_inf le_sup_right le_sup_right)))

theorem cut_leak_sort (x y z w : V.Sub) :
    (x ⊓ z).leak (y ⊓ w) + (x ⊔ z).leak (y ⊔ w) ≤ x.leak y + z.leak w := by
  unfold Sub.leak; linarith [dim_sort x y z w, x.dim_inf_add_sup z]

theorem cut_image_leak_sort (f : V ⟶ₕ W) (x z : V.Sub) (y w : W.Sub) :
    (f.image (x ⊓ z)).leak (y ⊓ w) + (f.image (x ⊔ z)).leak (y ⊔ w) ≤
      (f.image x).leak y + (f.image z).leak w := by
  rw [Hom.image_sup]
  exact le_trans (add_le_add (Sub.leak_mono_left
    (le_inf (f.image_mono inf_le_left) (f.image_mono inf_le_right)) _) le_rfl)
    (cut_leak_sort ..)

theorem cut_image_leak_comp (f : V ⟶ₕ W) (g : W ⟶ₕ U)
    (x : V.Sub) (y : W.Sub) (z : U.Sub) :
    ((g.comp f).image x).leak z ≤ (f.image x).leak y + (g.image y).leak z := by
  rw [Hom.image_comp]
  exact (Sub.leak_triangle _ (g.image y) _).trans (add_le_add (g.leak_image_le ..) le_rfl)

theorem cut_image_leak_add (f g : V ⟶ₕ W) (x : V.Sub) (y : W.Sub) :
    ((f+g).image x).leak y ≤ (f.image x).leak y + (g.image x).leak y := by
  have h : (f+g).image x ≤ f.image x ⊔ g.image x := Hom.image_le_iff.mpr fun _ p => by
    rw [Hom.add_apply]
    exact Sub.mem_sup.mpr ⟨_,f.mem_image_of_mem p,_,g.mem_image_of_mem p,rfl⟩
  exact (Sub.leak_mono_left h y).trans (by simpa using Sub.leak_sup_le (f.image x) (g.image x) y y)

/-! ## Leakage -/

theorem over_sort (X Y Z T : V.Flag) :
    (X ⊓ Z).over (Y ⊓ T) + (X ⊔ Z).over (Y ⊔ T) ≤ X.over Y + Z.over T := by
  layer t; exact cut_leak_sort ..

theorem leak_sort (f : V ⟶ₕ W) (X Z : V.Flag) (Y T : W.Flag) :
    (X ⊓ Z).leak f (Y ⊓ T) + (X ⊔ Z).leak f (Y ⊔ T) ≤ X.leak f Y + Z.leak f T := by
  layer t; exact cut_image_leak_sort ..

@[simp] theorem leak_id : X.leak (Hom.id V) Y = X.over Y := by
  layer t
  have e : (Hom.id V).image (X.cut t) = X.cut t := by ext; simp [Hom.mem_image]
  rw [e]

variable (X) (f : V ⟶ₕ W) (Z : W.Flag)

theorem leak_nonneg : 0 ≤ X.leak f Z := by layer t; exact Sub.leak_nonneg ..

@[simp] theorem leak_zero : X.leak 0 Z = 0 := by
  layer t
  rw [Sub.leak_eq_zero,Hom.image_le_iff]
  simp

@[simp] theorem leak_neg : X.leak (-f) Z = X.leak f Z := by
  layer t
  have e : (-f).preimage (Z.cut t) = f.preimage (Z.cut t) := by ext; simp
  rw [Hom.leak_image, Hom.leak_image, e]

theorem leak_add (g : V ⟶ₕ W) : X.leak (f+g) Z ≤ X.leak f Z + X.leak g Z :=
  by layer t; exact cut_image_leak_add ..

theorem leak_comp (g : W ⟶ₕ U) (T : U.Flag) : X.leak (g.comp f) T ≤ X.leak f Z + Z.leak g T :=
  by layer t; exact cut_image_leak_comp ..

theorem leak_triangle (Y : V.Flag) (T : W.Flag) : X.leak f Z ≤ X.over Y + Y.leak f T + T.over Z :=
  by
  layer t
  refine (Sub.leak_triangle _ _ _).trans (add_le_add ?_ le_rfl)
  exact (Sub.leak_triangle _ _ _).trans (add_le_add (f.leak_image_le ..) le_rfl)

theorem leak_eq_zero (h : ∀ t, f.image (X.cut t) ≤ Z.cut t) : X.leak f Z = 0 :=
  by layer t; exact Sub.leak_eq_zero.mpr (h t)

variable {X Z} {a b : ℝˢ}

theorem Within.leak_le_rank (hx : X.Within a b) (hz : Z.Within a b)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod) :
    X.leak f Z ≤ max (G.res b - G.res a) 0 * f.rank := by
  rw [← Piece.integral_pulse _ _ ma mb]
  layer t
  split
  · exact (Sub.leak_le_dim ..).trans (Sub.dim_mono (f.image_le_range _))
  · next h =>
      rcases le_or_gt t a with e|e
      · simp [hz.low e]
      · simp [hx.high (not_le.mp (mt (And.intro e) h))]

theorem Within.over_le_dim (hx : X.Within a b) (hy : Y.Within a b)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod) :
    X.over Y ≤ max (G.res b - G.res a) 0 * V.dim :=
  calc
    _ = X.leak (Hom.id _) Y := leak_id.symm
    _ ≤ _ := (hx.leak_le_rank _ hy ma mb).trans (mul_le_mul_of_nonneg_left
      ((Hom.id _).rank_le_left) (le_max_right ..))

/-- Lift is Lipschitz in d₁ given bounded slopes. -/
theorem lift_sub_le (X Y : V.Flag) (h : V.Sub → G.R) (k : G.R)
    (slope : ∀ x y, x ≤ y → |h y - h x| ≤ k * (y.dim - x.dim))
    (l : Legal h := by legal) :
    X.lift h - Y.lift h ≤ k * X.d₁ Y := by
  layer t
  unfold Sub.leak
  rw [inf_comm (Y.cut t)]
  cash [slope (X.cut t ⊓ Y.cut t) _ inf_le_left, slope (X.cut t ⊓ Y.cut t) _ inf_le_right]

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

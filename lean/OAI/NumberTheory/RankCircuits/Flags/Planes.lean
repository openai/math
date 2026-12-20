module
public import OAI.NumberTheory.RankCircuits.Flags.Flat
public import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj}

@[cash_rule rhs, trop_trigger Obj.mass]
theorem Obj.mass_nonneg (V : A.Obj) : 0 ≤ V.mass := by
  flat (0 : V.Pt)
  cash

@[simp] theorem Obj.const_zero : V.const 0 = 0 := rfl

namespace Pt
variable (X Y : V.Pt)

@[cash_rule rhs, trop_trigger d]
theorem d_nonneg : 0 ≤ X.d Y := (Scale.R.sqrt_props _).1

@[cash_rule rhs, trop_trigger norm]
theorem norm_nonneg : 0 ≤ X.norm := d_nonneg ..

@[cash_rule rhs, trop_trigger d₁]
theorem d₁_nonneg : 0 ≤ X.d₁ Y := by flat X Y; cash

@[cash_rule rhs, trop_trigger owe]
theorem owe_nonneg (a : g.R) : 0 ≤ X.owe Y a := by flat X Y; cash

@[cash_rule rhs, trop_trigger tail]
theorem tail_nonneg (a : g.R) : 0 ≤ X.tail Y a := d_nonneg ..

theorem d_comm : X.d Y = Y.d X := by
  have : X.d Y ^ 2 = Y.d X ^ 2 := by flat X Y; cash
  cash

@[simp] theorem d_eq_zero : X.d Y = 0 ↔ X = Y := by
  rw [show (X.d Y = 0) = (X.d Y ^ 2 = 0) by simp]
  constructor
  · intro h; flat X Y using h <;> cash
  · rintro rfl; flat X; cash

@[simp] theorem d_self : X.d X = 0 := (d_eq_zero ..).mpr rfl
@[simp] theorem d_zero : X.d 0 = X.norm := rfl
@[simp] theorem zero_d : (0 : V.Pt).d X = X.norm := d_comm ..
@[simp] theorem norm_eq_zero : X.norm = 0 ↔ X = 0 := d_eq_zero ..
@[simp] theorem norm_zero : (0 : V.Pt).norm = 0 := d_self _

theorem pair_comm : X.pair Y = Y.pair X := by flat X Y; cash
@[simp] theorem pair_zero : X.pair 0 = 0 := by flat X; cash
@[simp] theorem zero_pair : (0 : V.Pt).pair X = 0 := by flat X; cash
@[simp] theorem tr_zero : (0 : V.Pt).tr = 0 := by flat (0 : V.Pt); cash
@[simp] theorem pair_self : X.pair X = X.norm ^ 2 := by flat X; cash
theorem d_sq : X.d Y ^ 2 = X.norm ^ 2 + Y.norm ^ 2 - 2 * X.pair Y := by flat X Y; cash
theorem d_sq_pair : X.d Y ^ 2 = X.pair X + Y.pair Y - 2 * X.pair Y := by flat X Y; cash

theorem d₁_comm : X.d₁ Y = Y.d₁ X := by flat X Y; cash
@[simp] theorem d₁_self : X.d₁ X = 0 := by flat X; cash
@[simp] theorem d₁_eq_zero : X.d₁ Y = 0 ↔ X = Y := by
  exact ⟨fun h => by flat X Y using h <;> cash, by rintro rfl; simp⟩

/-! ## Algebra of points -/

@[simp] theorem add_zero_pt : X + 0 = X := by flat X; cash
@[simp] theorem zero_add_pt : 0 + X = X := by flat X; cash
theorem add_comm_pt : X + Y = Y + X := by flat X Y; cash

@[simp] theorem zero_smul_pt : (0 : g.R) • X = 0 := by flat X; cash
@[simp] theorem one_smul_pt : (1 : g.R) • X = X := by flat X; cash
@[simp] theorem smul_zero_pt (a : g.R) : a • (0 : V.Pt) = 0 := by flat (0 : V.Pt); cash
theorem smul_add_pt (a : g.R) : a • (X + Y) = a • X + a • Y := by flat X Y; cash
@[simp] theorem shift_zero : X.shift 0 = X := by flat X; cash
@[simp] theorem zero_shift (a : g.R) : (0 : V.Pt).shift a = V.const a := by flat (0 : V.Pt); cash
@[simp] theorem shift_shift (a b : g.R) : (X.shift a).shift b = X.shift (a+b) := by flat X; cash
@[simp] theorem shift_neg_shift (a : g.R) : (X.shift a).shift (-a) = X := by flat X; cash
theorem shift_add (a : g.R) : X.shift a + Y = (X + Y).shift a := by flat X Y; cash

theorem seg_eq {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) : X.seg Y t = (1-t) • X + t • Y :=
  by flat X Y; cash
@[simp] theorem seg_self (t : g.R) : X.seg X t = X := by flat X; cash
@[simp] theorem seg_zero : X.seg Y 0 = X := by flat X Y; cash
@[simp] theorem seg_one : X.seg Y 1 = Y := by flat X Y; cash
theorem seg_comm (t : g.R) : X.seg Y t = Y.seg X (1-t) := by
  flat X Y
  rw [show min (max (1-t) 0) 1 = 1 - min (max t 0) 1 by cash]
  cash

/-! ## Traces and constants -/

@[simp] theorem tr_const (a : g.R) : (V.const a).tr = a * V.mass := by flat (0 : V.Pt); cash
@[simp] theorem pair_const (a : g.R) : X.pair (V.const a) = a * X.tr := by flat X; cash
@[simp] theorem const_pair (a : g.R) : (V.const a).pair X = a * X.tr := by flat X; cash
@[simp] theorem tr_add : (X+Y).tr = X.tr + Y.tr := by flat X Y; cash
@[simp] theorem tr_shift (a : g.R) : (X.shift a).tr = X.tr + a * V.mass := by flat X; cash
@[simp] theorem tr_smul (t : g.R) : (t • X).tr = max t 0 * X.tr := by flat X; cash
theorem tr_seg {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) : (X.seg Y t).tr = (1-t)*X.tr + t*Y.tr :=
  by flat X Y; cash
theorem tr_inf_add_tr_sup : (X ⊓ Y).tr + (X ⊔ Y).tr = X.tr + Y.tr := by flat X Y; cash

@[simp] theorem pair_shift (a : g.R) : X.pair (Y.shift a) = X.pair Y + a * X.tr :=
  by flat X Y; cash
@[simp] theorem shift_pair (a : g.R) : (X.shift a).pair Y = X.pair Y + a * Y.tr :=
  by flat X Y; cash
@[simp] theorem pair_smul (t : g.R) : X.pair (t • Y) = max t 0 * X.pair Y := by flat X Y; cash
@[simp] theorem smul_pair (t : g.R) : (t • X).pair Y = max t 0 * X.pair Y := by flat X Y; cash

/-! ## Order and owe -/

@[simp] theorem shift_le_shift (a : g.R) : X.shift a ≤ Y.shift a ↔ X ≤ Y := by
  constructor <;> intro h <;> flat X Y using h <;> cash
theorem owe_eq (a : g.R) : X.owe Y a = (X.shift a ⊔ Y).tr - Y.tr := rfl
@[simp] theorem owe_eq_zero (a : g.R) : X.owe Y a = 0 ↔ X.shift a ≤ Y := by
  constructor <;> intro h <;> flat X Y using h <;> cash
@[simp] theorem owe_self (a : g.R) : X.owe X a = max a 0 * V.mass := by flat X; cash
theorem owe_neg (a : g.R) : X.owe Y a - Y.owe X (-a) = X.tr - Y.tr + a * V.mass :=
  by flat X Y; cash
theorem owe_shift (a b : g.R) : (X.shift b).owe Y a = X.owe Y (a+b) := by flat X Y; cash
theorem owe_shift_right (a b : g.R) : X.owe (Y.shift b) a = X.owe Y (a-b) := by flat X Y; cash
@[simp] theorem owe_shift_shift (a b : g.R) : (X.shift b).owe (Y.shift b) a = X.owe Y a :=
  by flat X Y; cash
theorem tail_eq (a : g.R) : X.tail Y a = (X.shift a ⊔ Y).d Y := rfl
@[simp] theorem tail_eq_zero (a : g.R) : X.tail Y a = 0 ↔ X.shift a ≤ Y := by simp [tail_eq]
theorem tail_sum (a : g.R) : X.tail Y a ^ 2 + Y.tail X (-a) ^ 2 = (X.shift a).d Y ^ 2 := by
  flat X Y with x y
  cash [x-y+a]

variable {X Y}

theorem tr_mono (h : X ≤ Y) : X.tr ≤ Y.tr := by flat X Y using h; cash

theorem eq_of_le_of_tr_ge (h : X ≤ Y) (e : Y.tr ≤ X.tr) : X = Y := by
  flat X Y using h,e <;> cash

theorem shift_mono (h : X ≤ Y) {a b : g.R} (e : a ≤ b) : X.shift a ≤ Y.shift b := by
  flat X Y using h; cash

theorem smul_mono (h : X ≤ Y) (t : g.R) : t • X ≤ t • Y := by flat X Y using h; cash

theorem seg_mono {U Z : V.Pt} (h : X ≤ Y) (k : U ≤ Z) (t : g.R) :
    X.seg U t ≤ Y.seg Z t :=
  add_le_add_pt (smul_mono h _) (smul_mono k _)

/-! ## Box -/

theorem box.mono {a b : g.R} (h : X.box a) (e : a ≤ b) : X.box b := by
  flat X using h; cash

theorem box.add {a b : g.R} (h : X.box a) (k : Y.box b) : (X+Y).box (a+b) := by
  flat X Y using h,k; cash

theorem box.smul {a : g.R} (h : X.box a) (t : g.R) : (t • X).box (max t 0 * a) := by
  flat X using h; cash

theorem box.seg {a : g.R} (h : X.box a) (k : Y.box a) (t : g.R) :
    (X.seg Y t).box a :=
  ⟨by simpa using seg_mono h.1 k.1 t, by simpa using seg_mono h.2 k.2 t⟩

theorem box.clip {a : g.R} (h : X.box a) : X.clip a = X := by flat X using h; cash

theorem box_zero {a : g.R} (h : 0 ≤ a) : (0 : V.Pt).box a := by flat (0 : V.Pt); cash

theorem clip_box (X : V.Pt) {a : g.R} (h : 0 ≤ a) : (X.clip a).box a := by flat X; cash

theorem box.norm_sq {a : g.R} (h : X.box a) : X.norm ^ 2 ≤ a^2 * V.mass := by
  flat X using h; cash

theorem box.tail_zero {a b c : g.R} (h : X.box a) (k : Y.box b) (e : a+b+c ≤ 0) :
    X.tail Y c = 0 := by
  rw [tail_eq_zero]
  flat X Y using h,k; cash

theorem box.d_sq_le {a b : g.R} (h : X.box a) (k : Y.box b) :
    X.d Y ^ 2 ≤ (a+b) * X.d₁ Y := by flat X Y using h,k; cash

theorem subsingleton_of_mass_zero (h : V.mass = 0) : Subsingleton V.Pt := by
  constructor
  intro X Y
  flat X Y using h <;> cash

end Pt
end OAI.NumberTheory.RankCircuits.Arena

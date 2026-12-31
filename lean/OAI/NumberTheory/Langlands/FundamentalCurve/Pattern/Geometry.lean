module

public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Twist

/-! Pose geometry for graph patterns. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]

local notation "Z" => TimeGroup K

/-- Triangle inequality `fc:gates:triangle`. -/
def Triangle (a b c : Pattern Z) : Prop :=
  ∀ x ∈ a.carrier, ∀ y ∈ b.carrier,
    x * y ∈ c.carrier ∧ a x + b y / scale x ≤ c (x * y)

theorem triangle_left [T2Space K] (b : Pattern Z) : (single 1 0).Triangle b b := by
  intro x hx y hy
  simp only [carrier_single, Set.mem_singleton_iff] at hx
  simp [hx, hy]

theorem triangle_right [T2Space K] (a : Pattern Z) : a.Triangle (single 1 0) a := by
  intro x hx y hy
  simp only [carrier_single, Set.mem_singleton_iff] at hy
  simp [hy, hx]

variable [IsTopologicalGroup K]

/-- Pullback action for independent left translations. -/
def shiftTwist (x y : Z) : Twist Z Z where
  base := (Homeomorph.mulLeft x).trans (Homeomorph.divRight y)
  factor _ := scale x
  continuous := continuous_const
  pos _ := scale_pos _

/-- Pull back along `(x ·, y ·)`. -/
def shift (b : Pattern Z) (x y : Z) : Pattern Z :=
  b.twist (shiftTwist x y)

@[simp] theorem mem_carrier_shift (b : Pattern Z) (x y z : Z) :
    z ∈ (b.shift x y).carrier ↔ x * z / y ∈ b.carrier := Iff.rfl

@[simp] theorem shift_apply (b : Pattern Z) (x y z : Z) :
    b.shift x y z = scale x * b (x * z / y) := rfl

@[simp] theorem shift_one (b : Pattern Z) : b.shift 1 1 = b := by
  refine ext' ?_ ?_
  · ext; simp
  · simp

theorem shift_mul (b : Pattern Z) (x y x' y' : Z) :
    b.shift (x * x') (y * y') = (b.shift x y).shift x' y' := by
  refine ext' ?_ ?_
  · ext; simp [div_eq_mul_inv,mul_assoc]
  · intro z
    simp [div_eq_mul_inv,mul_assoc,scale_mul,mul_left_comm (scale x)]

@[simp] theorem shift_inv (b : Pattern Z) (x y : Z) :
    (b.shift x y).shift x⁻¹ y⁻¹ = b := by
  simp [← shift_mul]

/-- Pullback action for interchanging legs. -/
def flipTwist : Twist Z Z where
  base := Homeomorph.inv Z
  factor z := scale z⁻¹
  continuous := continuous_scale.comp continuous_inv
  pos _ := scale_pos _

/-- Interchange legs, `\check b`. -/
def flip (b : Pattern Z) : Pattern Z := b.twist flipTwist

@[simp] theorem mem_carrier_flip (b : Pattern Z) (z : Z) :
    z ∈ b.flip.carrier ↔ z⁻¹ ∈ b.carrier := Iff.rfl

@[simp] theorem flip_apply (b : Pattern Z) (z : Z) :
    b.flip z = scale z⁻¹ * b z⁻¹ := rfl

@[simp] theorem flip_flip (b : Pattern Z) : b.flip.flip = b := by
  refine ext' ?_ ?_
  · ext; simp
  · intro z
    simp [inv_mul_cancel_left₀ (scale_ne_zero _)]

theorem flip_shift (b : Pattern Z) (x y : Z) :
    (b.shift x y).flip = b.flip.shift y x := by
  refine ext' ?_ ?_
  · ext; simp [div_eq_mul_inv,mul_assoc]
  · intro z
    simp [div_eq_mul_inv,mul_assoc,scale_mul,mul_left_comm (scale x)]
    rw [mul_left_comm (scale y),mul_inv_cancel_left₀ (scale_ne_zero _)]

section
variable {a b : Pattern (TimeGroup K)}

theorem Margin.shift (h : a.Margin b) (x y : TimeGroup K) :
    (a.shift x y).Margin (b.shift x y) :=
  h.twist (shiftTwist x y)

theorem Envelope.shift (h : a.Envelope b) (x y : TimeGroup K) :
    (a.shift x y).Envelope (b.shift x y) :=
  h.twist (shiftTwist x y)

theorem IsCutoff.shift (h : a.IsCutoff) (x y : TimeGroup K) :
    (a.shift x y).IsCutoff :=
  h.twist (shiftTwist x y)

theorem Tightens.shift {F : ℕ → Pattern (TimeGroup K)} (h : a.Tightens F) (x y : TimeGroup K) :
    (a.shift x y).Tightens (fun n => (F n).shift x y) :=
  h.twist (shiftTwist x y) (F := F)

theorem Margin.flip (h : a.Margin b) :
    (a.flip).Margin (b.flip) :=
  h.twist _

theorem Envelope.flip (h : a.Envelope b) :
    (a.flip).Envelope (b.flip) :=
  h.twist _

theorem IsCutoff.flip (h : a.IsCutoff) :
    (a.flip).IsCutoff :=
  h.twist _

theorem Tightens.flip {F : ℕ → Pattern (TimeGroup K)} (h : a.Tightens F) :
    (a.flip).Tightens (fun n => (F n).flip) :=
  h.twist _ (F := F)

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

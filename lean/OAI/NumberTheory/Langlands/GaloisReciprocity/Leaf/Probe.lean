module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Sensor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Remain
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Deck

/-! A probe reads two cuts on a broad tape and reports their local overlap. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open ArithmeticIntersections OrderDual _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static}

structure Probe (k : Seat R K) (F : Surface K S) (X : Shape K)
    (v : R.Place) (d : ℝ) where
  a : MountOp S R
  D : LowDeck k a F
  valid : a.Valid
  deck : D.Good
  law : F.SlotLaw
  reg : X.Regular
  w : ℝ
  wide : X.thick.mass < w
  width : 0 ≤ d
  weight : v.weight = 1
  rat : v.canSpec.Rat
  walk : v.Eval → Setoid K.Z

namespace Probe

variable {k : Seat R K} {F : Surface K S} {X : Shape K} {v : R.Place} {d : ℝ}
  (P : Probe k F X v d) {A : Alphabet} (x y : (F.slot X).Cut A)

abbrev pad (A : Alphabet) := P.a.r.tile A
abbrev space (A : Alphabet) := k.ET (P.pad A) P.w

/-- Read in emitter order. -/
def read : (P.space A).Cutᵒᵈ := P.D.read x P.w

def sensor : Sensor F X v.law where
  walk := P.walk
  ol x y e := e.overlap v.canSpec d _ (P.read x).ofDual (P.read y).ofDual

@[simp] theorem read_inf : P.read (x ⊓ y) = P.read x ⊓ P.read y := by
  unfold read; rw [P.deck.read_inf]; rfl

@[simp] theorem read_sup : P.read (x ⊔ y) = P.read x ⊔ P.read y := by
  unfold read; rw [P.deck.read_sup]; rfl

@[simp] theorem read_bot : P.read (⊥ : (F.slot X).Cut A) = ⊥ := by
  unfold read; rw [P.deck.read_bot]; rfl

theorem rk_read : rk (P.read x) = (F.occ x).mass :=
  P.deck.rk_read P.wide x

variable {x y}

theorem read_disjoint (hd : x ⊓ y = ⊥) : P.read x ⊓ P.read y = ⊥ := by
  rw [← P.read_inf, hd, P.read_bot]

theorem read_mono (h : x ≤ y) : P.read x ≤ P.read y := by
  rw [← inf_eq_left, ← P.read_inf, inf_eq_left.mpr h]

theorem d_read (hx : Paid x) :
    (P.space A).d (P.read x).ofDual =
      ↑(-(charge x - X.otherMass * (X.mass * rk x) + P.w * Side.high.mass (F.occ x)) : ℝ) := by
  rw [EReal.coe_neg, EReal.coe_add, EReal.coe_sub, hx.coe_charge]
  apply neg_eq_iff_eq_neg.mp
  exact P.deck.ht_read P.reg P.wide x

theorem rational (hx : Paid x) : (P.space A).Rational (P.read x).ofDual := by
  rw [← Arith.Bundle.d_ne_bot, P.d_read hx]
  exact (EReal.bot_lt_coe _).ne'

theorem defect_eq (hx : Paid x) (hy : Paid y) (hd : x ⊓ y = ⊥) :
    defect x y = heightDefect _ (P.read x).ofDual (P.read y).ofDual := by
  have hh : (P.read (x ⊓ y)).ofDual = ⊤ := by rw [hd, P.read_bot]; rfl
  have he : (P.read (x ⊔ y)).ofDual = (P.read x).ofDual ⊓ (P.read y).ofDual := by
    rw [P.read_sup]; rfl
  have hz : charge (x ⊓ y) = 0 := by simp [hd, charge]
  have hm : Side.high.mass (F.occ (x ⊓ y)) + Side.high.mass (F.occ (x ⊔ y)) =
      Side.high.mass (F.occ x) + Side.high.mass (F.occ y) := by
    rw [← Side.mass_add, ← Side.mass_add]
    exact Side.mass_congr _ (P.law.occ_mod x y)
  rw [defect, heightDefect, ← hh, ← he, P.d_read hx, P.d_read hy, P.d_read (hx.inf hy),
      P.d_read (hx.sup hy), hz]
  simp only [EReal.toReal_coe]
  linear_combination P.w * hm - X.otherMass * X.mass * rk_sup_add_rk_inf x y

theorem rest_eq (hx : Paid x) (hy : Paid y) (hd : x ⊓ y = ⊥) :
    P.sensor.rest x y = remain v.canSpec d _ (P.read x).ofDual (P.read y).ofDual := by
  rw [Sensor.rest, P.defect_eq hx hy hd]
  rfl

theorem rest_nn (hx : Paid x) (hy : Paid y) (hd : x ⊓ y = ⊥) :
    0 ≤ P.sensor.rest x y := by
  rw [P.rest_eq hx hy hd]
  exact remain_nn P.rat P.weight _ (P.rational hx) (P.rational hy) (P.read_disjoint hd)

theorem rest_mono {x' y' : (F.slot X).Cut A}
    (hx : Paid x) (hy : Paid y) (hx' : Paid x') (hy' : Paid y')
    (hd : x' ⊓ y' = ⊥) (le₁ : x ≤ x') (le₂ : y ≤ y') :
    P.sensor.rest x y ≤ P.sensor.rest x' y' := by
  have hs : x ⊓ y = ⊥ := bot_unique ((inf_le_inf le₁ le₂).trans_eq hd)
  rw [P.rest_eq hx hy hs, P.rest_eq hx' hy' hd]
  exact remain_mono P.rat P.weight _ (P.rational hx) (P.rational hy)
    (P.rational hx') (P.rational hy') (P.read_disjoint hd) (P.read_mono le₁) (P.read_mono le₂)

end Probe
end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Koszul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The negative pressure estimate

P8 A5. At one threshold, use exactly the width needed by `N.meet`.
A "coupon" represents any rebate successfully charged against height
submodularity on this slice, e.g., a sum of deficits upon specializing
the meet.

* Crude estimate: the height of `j` plus that of a full slot.
  Sufficient for reply price, almost-everywhere finiteness, and
  mismatch. Only uses nonnegativity of join price.
* Sharp estimate: lower-bound the join price by the scalar slope.
  Yields the paired correction needed for the pressure law.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open OrderDual ArithmeticIntersections _root_.MeasureTheory Set

variable {K : Sky} {S : Static} {R : Arith} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {D : Deck k b F} {A : Alphabet}
variable {L X : Shape K}

/-- Our main working assumptions, coupling the background to a
specified activation `x`. -/
structure Burn (D : Deck k b F) (x : (F.slot L).Cut A) (ε : ℝ) : Prop
    extends FurnaceData D where
  envelopes : D.Envelopes
  scalar (s : Side) {X : Shape K} (h : X.Regular) {w} (hw : s.mass X.thick < w)
      (v : k.Ecut (b.r.tile A) w)
      (hv : k.slot (b.r.tile A) w (s.form X.thick) ≤ v) :
    ↑(s.flip.mass X.thick * (w - rk v) : ℝ) ≤ k.ht (b.r.tile A) w v
  active : L.Active
  fuel : F.fuel x ≤ ε

variable {x : (F.slot L).Cut A} {N : D.Negative x} {ε t σ : ℝ}

/-- Slice for computing reply costs at `X`, at width `breadth L X t`. -/
structure Slice (N : D.Negative x) (ε t σ : ℝ) (X : Shape K) : Prop
    extends Burn D x ε, SlopeAt N ε t σ where
  reg : X.Regular
  apart : L.Apart X

/-- A rebate from height submodularity. -/
def Coupon {w : ℝ} {C : R.Bundle} (u v : k.Ecut C w) (g : ℝ) : Prop :=
  k.ht C w (u ⊔ v) + k.ht C w (u ⊓ v) + (g : EReal) ≤ k.ht C w u + k.ht C w v

/-- Width needed to meet the target slot. -/
def breadth (L X : Shape K) (t : ℝ) : ℝ := t * L.mass + L.side.mass X.thick

def Redeemed (N : D.Negative x) (X : Shape K) (t g : ℝ) : Prop :=
  Coupon (N.j t (breadth L X t))
    ((D L.side).read (⊤ : (F.slot X).Cut A) (breadth L X t)) g

/-- Crude price bound at a slice. -/
def crude (L X : Shape K) (ε σ : ℝ) : ℝ :=
  X.energy + L.mass * L.side.flip.mass X.thick + ε + L.side.mass X.thick * σ

theorem Burn.nonneg (h : Burn D x ε) : 0 ≤ ε :=
  EReal.coe_nonneg.mp ((fuel_nonneg x).trans h.fuel)

namespace Slice

variable (h : Slice N ε t σ X)

include h

theorem broad : L.side.mass X.thick < breadth L X t :=
  lt_add_of_pos_left _ (mul_pos h.mem.1 h.active.pos)

theorem pos : 0 < breadth L X t :=
  (L.side.mass_nonneg _).trans_lt h.broad

omit h in
theorem le_breadth : t * L.mass ≤ breadth L X t :=
  le_add_of_nonneg_right (L.side.mass_nonneg _)

theorem meet :
    N.j t (breadth L X t) ⊓
      (D L.side).read (⊤ : (F.slot X).Cut A) (breadth L X t) =
    (D L.side).read ((F.reply X x).ge t) (breadth L X t) :=
  N.meet h.mem _ h.apart le_rfl

theorem zero : Redeemed N X t 0 := by
  unfold Redeemed Coupon
  rw [EReal.coe_zero, add_zero]
  exact (h.mech A).ht_sub h.pos ..

theorem j_le :
    k.ht (b.r.tile A) (breadth L X t) (N.j t (breadth L X t)) ≤
      ↑(ε + L.side.mass X.thick * σ : ℝ) := by
  convert h.bound (le_breadth (L := L) (X := X)) using 3
  simp [breadth]

theorem rough {g : ℝ} (hg : Redeemed N X t g) :
    (F.fee X).bill ((F.reply X x).ge t) + (g : EReal) ≤ ↑(crude L X ε σ) := by
  unfold Redeemed Coupon at hg
  rw [h.meet] at hg
  refine le_trans ?_ (hg.trans ?_)
  · apply add_le_add _ le_rfl
    refine le_trans ?_ (le_add_of_nonneg_left ((h.mech A).ht_nonneg h.pos _))
    rw [Surface.reply, Beam.ge_flag, h.ht_reduce _ h.reg h.broad]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.broad.le) (Side.mass_nonneg ..)) (rk_nonneg _)))
  · rw [h.ht_top _ h.reg h.broad]
    refine (add_le_add h.j_le le_rfl).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, breadth, add_sub_cancel_right, crude]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left h.active.pos.le h.mem.2.le) (L.side.flip.mass_nonneg X.thick)]

theorem redeemed_le {g : ℝ} (hg : Redeemed N X t g) : g ≤ crude L X ε σ :=
  EReal.coe_le_coe_iff.mp ((le_add_of_nonneg_left ((F.fee X).bill_nonneg _)).trans (h.rough hg))

theorem bill_le : (F.fee X).bill ((F.reply X x).ge t) ≤ ↑(crude L X ε σ) := by
  simpa using h.rough h.zero

theorem bill_finite : (F.fee X).bill ((F.reply X x).ge t) ≠ ⊤ :=
  (h.bill_le.trans_lt (EReal.coe_lt_top _)).ne

theorem join_cost :
    let s := L.side.flip.mass X.thick
    let w := breadth L X t
    let r := L.side.mass X.thick
    let a := rk x - (F.resp x).pair (Score2.ind ((F.resp x).ge t))
    let l := rk ((F.resp x).ge t)
    ↑((w - r) * s * (1 - l) - L.mass * s * a : ℝ) ≤
      k.ht (b.r.tile A) w
        (N.j t w ⊔ (D L.side).read (⊤ : (F.slot X).Cut A) w) := by
  dsimp only
  refine le_trans ?_ (h.scalar L.side h.reg h.broad _
    (((h.good _).read_top (fit h.broad)).ge.trans le_sup_right))
  have e := rk_sup_add_rk_inf (N.j t (breadth L X t))
    ((D L.side).read (⊤ : (F.slot X).Cut A) (breadth L X t))
  rw [h.meet, Surface.reply, Beam.ge_flag, h.rk_reduce _ h.broad, h.rk_top _ h.broad,
    N.rk_j h.mem le_breadth, ← eq_sub_iff_add_eq] at e
  rw [e]
  exact le_of_eq (congrArg _ (by ring))

omit h in
private theorem algebra (w r s c a l g j E : ℝ) (B : EReal)
    (h : ↑((w - r) * s * (1 - l) - c*s*a : ℝ) +
         (B + ↑((w - r) * s * l : ℝ)) + g ≤
      (j : EReal) + ↑(E + (w - r)*s : ℝ)) :
    B ≤ ↑(E + j + c*s*a - g : ℝ) := by
  rw [add_comm B, ← add_assoc _ _ B, add_right_comm _ B] at h
  simp only [← EReal.coe_add] at h
  apply EReal.addLECancellable_coe _ (h.trans _)
  rw [← EReal.coe_add]
  exact le_of_eq (congrArg _ (by ring))

theorem sharp {g : ℝ} (hg : Redeemed N X t g) :
    (F.fee X).bill ((F.reply X x).ge t) ≤
      ↑(X.energy + (ε + L.side.mass X.thick * σ)
        + L.mass * L.side.flip.mass X.thick *
          (rk x - (F.resp x).pair (Score2.ind ((F.resp x).ge t))) - g : ℝ) := by
  unfold Redeemed Coupon at hg
  rw [h.meet, h.ht_top _ h.reg h.broad, Surface.reply,
    Beam.ge_flag, h.ht_reduce _ h.reg h.broad] at hg
  rw [Surface.reply, Beam.ge_flag]
  exact algebra _ _ _ _ _ _ _ _ _ _
    (((add_le_add (add_le_add h.join_cost le_rfl) le_rfl).trans hg).trans
      (add_le_add h.j_le le_rfl))

end Slice
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Premium
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.SlabLaw

/-!
# One-shot bounds by the scalar deficit

For finite-fee cuts in two slots in a setting, `cross` is the
(deck-independent) submodularity slack of ξ on the slots viewed inside
their sum slot. Their pair intersection has rank bounded by this cross,
by specialization gains. Also, the gap (deficit) is **monotone**. So
it's bounded by the scalar deficit (at full slots). This avoids having to
identify all the extraneous charges in the deficit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {s : Side} {D : SideDeck k b F s}
variable {X Y U V : Shape K} {d : Shot} {w t : ℝ} {A : Alphabet}

abbrev Paid (F : Surface K S) (x : (F.slot X).Cut A) : Prop :=
  (F.fee X).bill x ≠ ⊤

/-- The real intercept, used for finite fees. -/
def value (F : Surface K S) (x : (F.slot X).Cut A) : ℝ := (F.xi x).toReal

namespace Paid

variable {x y : (F.slot X).Cut A}

theorem top : Paid F (⊤ : (F.slot X).Cut A) := by simp [Paid]

theorem both (hx : Paid F x) (hy : Paid F y) : Paid F (x ⊔ y) ∧ Paid F (x ⊓ y) := by
  have ne := ((F.fee X).bill_submod x y).trans_lt (EReal.add_lt_top hx hy)
  have lo (x : (F.slot X).Cut A) : (F.fee X).bill x ≠ ⊥ :=
    ((by simp : (⊥ : EReal) < 0).trans_le ((F.fee X).bill_nonneg x)).ne'
  exact (EReal.add_ne_top_iff_ne_top₂ (lo _) (lo _)).mp ne.ne

theorem xi : Paid F x ↔ F.xi x ≠ ⊤ := by
  rw [Surface.xi, sub_eq_add_neg, ← EReal.coe_neg,
    EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]

theorem bill (hx : Paid F x) :
    (F.fee X).bill x = ↑(value F x + X.otherMass * F.len x : ℝ) := by
  have low := (F.fee X).bill_nonneg x
  have ne : F.xi x ≠ ⊥ := by
    rw [Surface.xi, sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_bot_iff.mpr ⟨((by simp : (⊥ : EReal) < 0).trans_le low).ne',
      EReal.coe_ne_bot _⟩
  rw [EReal.coe_add, value, EReal.coe_toReal (xi.mp hx) ne, Surface.xi, EReal.sub_add_cancel]

variable (hs : F.SlotLaw) (rx : X.Regular) (ru : U.Regular)
include hs rx ru

theorem into_iff (m : U.Starts X) (x : (F.slot U).Cut A) :
    Paid F (F.into m x) ↔ Paid F x := by rw [xi, xi, hs.xi_into m ru rx]

theorem res (m : U.Mask X) (hx : Paid F x) : Paid F ((F.res m).cut x) := by
  apply (into_iff hs rx ru m.starts _).mp
  change Paid F (F.into _ ((F.crop m.starts).cut x))
  rw [hs.into_crop]
  exact (both ((into_iff hs rx ru m.starts _).mpr top) hx).2

end Paid

theorem value_top (hs : F.SlotLaw) (rx : X.Regular) :
    value F (⊤ : (F.slot X).Cut A) = K.slotIntercept X.thick := by
  rw [value, Surface.xi, Fee.bill_top, hs.fee_total rx, hs.len_top, ← EReal.coe_sub,
    EReal.toReal_coe, Shape.otherMass, Shape.mass]
  cases X.side
  · rw [mul_comm]; rfl
  · rfl

def deficit (D : SideDeck k b F s) (p : Nat.Primes) (w t : ℝ)
    (x y : (F.slot X).Cut A) : ℝ :=
  value F x + value F y - value F (x ⊔ y) - rk (D.sp p w t x ⊓ D.sp p w t y)

namespace Ready

variable (r : D.Ready)
include r

section
variable {p : Nat.Primes} (hp : p ∈ k.m.retained)
variable (rx : X.Regular) (hw : (s.form X.thick).mass < w)
variable {x y x' y' : (F.slot X).Cut A}

include hp rx hw

local notation "σ" => D.sp p w t

theorem value_pay (hx : Paid F x) (hy : Paid F y) :
    value F (x ⊔ y) + value F (x ⊓ y) + (rk (σ x ⊓ σ y) - rk (σ (x ⊓ y))) ≤
      value F x + value F y := by
  have l := r.bill_one rx hw hp t x y
  rw [(hx.both hy).1.bill, (hx.both hy).2.bill, hx.bill, hy.bill] at l
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at l
  linear_combination l - X.otherMass * F.len_mod x y

theorem deficit_nonneg (hx : Paid F x) (hy : Paid F y) (dis : Disjoint x y) :
    0 ≤ D.deficit p w t x y := by
  have l := r.value_pay (t := t) hp rx hw hx hy
  have eq : σ (⊥ : (F.slot X).Cut A) = ⊥ := by
    rw [sp, r.deck.read_bot_apply, (r.law.station hp).sp_bot]
  have v : value F (⊥ : (F.slot X).Cut A) = 0 := by simp [value, Surface.xi]
  rw [dis.eq_bot, v, eq, rk_ap_bot] at l
  unfold deficit
  linarith

theorem deficit_left (hx : Paid F x) (hy : Paid F y) (hx' : Paid F x')
    (le : x ≤ x') (dis : Disjoint x' y) :
    D.deficit p w t x y ≤ D.deficit p w t x' y := by
  have l := r.value_pay (t := t) hp rx hw hx' (hx.both hy).1
  have meet : x' ⊓ (x ⊔ y) = x := by
    rw [inf_comm, sup_inf_assoc_of_le _ le, dis.symm.eq_bot, sup_bot_eq]
  rw [meet, ← sup_assoc, sup_eq_left.mpr le] at l
  have mx : σ x ≤ σ x' := r.sp_mono hp le
  have bound : rk (σ x ⊔ σ x' ⊓ σ y) ≤ rk (σ x' ⊓ σ (x ⊔ y)) :=
    rk_mono (sup_le (le_inf mx (r.sp_mono hp le_sup_left))
      (inf_le_inf le_rfl (r.sp_mono hp le_sup_right)))
  have add := rk_sup_add_rk_inf (σ x) (σ x' ⊓ σ y)
  rw [← inf_assoc, inf_eq_left.mpr mx] at add
  unfold deficit
  linear_combination l + bound - add

theorem deficit_bound (hx : Paid F x) (hy : Paid F y) (hx' : Paid F x') (hy' : Paid F y')
    (lx : x ≤ x') (ly : y ≤ y') (dis : Disjoint x' y') :
    0 ≤ D.deficit p w t x y ∧ D.deficit p w t x y ≤ D.deficit p w t x' y' := by
  refine ⟨r.deficit_nonneg hp rx hw hx hy (dis.mono lx ly),
    (r.deficit_left hp rx hw hx hy hx' lx (dis.mono_right ly)).trans ?_⟩
  have comm (v) : D.deficit p w t x' v = D.deficit p w t v x' := by
    rw [deficit, deficit, add_comm, sup_comm, inf_comm]
  rw [comm, comm]
  exact r.deficit_left hp rx hw hy hx' hy' ly dis.symm

end
end Ready
def together (X Y : Shape K) : Shape K := ⟨X.side, X.thick + Y.thick⟩

theorem first (X Y : Shape K) : X.Starts (together X Y) :=
  Eventually.of_forall fun z => le_add_of_nonneg_right (Y.thick.nonneg z)

theorem second (X Y : Shape K) : Y.Starts (together X Y) :=
  Eventually.of_forall fun z => le_add_of_nonneg_left (X.thick.nonneg z)

/-- Deck-independent cross price. -/
def cross (F : Surface K S) (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) : ℝ :=
  value F x + value F y - value F (F.into (first X Y) x ⊔ F.into (second X Y) y)

/-- Scalar cross price. -/
def priceTop (X Y : Shape K) : ℝ :=
  K.slotIntercept X.thick + K.slotIntercept Y.thick - K.slotIntercept (X.thick + Y.thick)

theorem regular_pair (hs : F.SlotLaw) (rx : X.Regular) (ry : Y.Regular) :
    (together X Y).Regular := by
  simpa [Side.join, together] using hs.regular_join X.side (fun i : Bool => if i then X else Y)
    (by rintro (_|_) <;> assumption)

namespace Ready

variable (r : D.Ready) (h : d.Setting k s X Y w t)
include r h

theorem cross_bounds (side : X.side = Y.side) (rx : X.Regular) (ry : Y.Regular)
    {x : (F.slot X).Cut A} {y : (F.slot Y).Cut A}
    (hx : Paid F x) (hy : Paid F y) :
    rk (D.pair d w t x y) ≤ cross F x y ∧
    cross F x y - rk (D.pair d w t x y) ≤
      priceTop X Y - rk (D.pair d w t (⊤ : (F.slot X).Cut A) (⊤ : (F.slot Y).Cut A)) := by
  have hs := r.slot
  have m := first X Y
  have n := second X Y
  have rt := regular_pair hs rx ry
  have hw : (s.form (together X Y).thick).mass < w := by
    simpa only [together, Side.mass_form, Side.mass_add] using h.broad
  let u : (F.slot (together X Y)).Cut A := F.into m ⊤
  let v : (F.slot (together X Y)).Cut A := F.into n ⊤
  have dis : Disjoint u v := by
    apply disjoint_iff.mpr
    dsimp [u,v]
    rw [hs.inf_into, hs.crop_into_of_apart n m h.aims.apart.symm, inf_top_eq, hs.into_bot]
  have both : u ⊔ v = ⊤ := by
    apply hs.eq_of_len le_top
    have l := F.len_mod u v
    rw [dis.eq_bot, Surface.len_bot, add_zero] at l
    rw [l]
    dsimp [u, v]
    rw [hs.len_into m rfl, hs.len_into n side.symm, hs.len_top, hs.len_top, hs.len_top]
    simp [Shape.mass, together, side]
  have eq (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
      D.deficit d.p w t (F.into m x) (F.into n y) =
        cross F x y - rk (D.pair d w t x y) := by
    rw [deficit, r.sp_into hw m, r.sp_into hw n, value, value,
      hs.xi_into m rx rt, hs.xi_into n ry rt]
    rfl
  have top : cross F (⊤ : (F.slot X).Cut A) (⊤ : (F.slot Y).Cut A) = priceTop X Y := by
    rw [cross, both, value_top hs rx, value_top hs ry, value_top hs rt]
    rfl
  rw [← sub_nonneg, ← top, ← eq, ← eq]
  exact r.deficit_bound (r.hp h) rt hw
    ((Paid.into_iff hs rt rx m _).mpr hx) ((Paid.into_iff hs rt ry n _).mpr hy)
    ((Paid.into_iff hs rt rx m _).mpr .top) ((Paid.into_iff hs rt ry n _).mpr .top)
    (hs.into_mono m le_top) (hs.into_mono n le_top) dis

end Ready
end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

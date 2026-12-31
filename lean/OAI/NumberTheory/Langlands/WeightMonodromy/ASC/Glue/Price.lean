module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Response
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Edge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Lace
import OAI.NumberTheory.Langlands.GaloisReciprocity.Socket.Modular
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.WidthOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Twisted price

An admissible nonnegative cost up to degree, and a monotonicity
bound above clear rectangles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped Topology NNReal

variable {A : Alphabet} {T : Twist b A} {X Y : Shape K}

/-- Width-edge price of a slot predicate in a twisted register. -/
def price (D : LowDeck k b F) (T : Twist b A) (z : (F.slot X).Cut A) :=
  k.edge T.bundle X.thick (D.read z)

/-- The ν modular tilt. -/
def freq (F : Surface K S) (z : (F.slot X).Cut A) :=
  (F.occ z).moment

theorem freq_continuous (s : F.SlotLaw) :
    letI := Ranked.metricSpace ((F.slot X).Cut A)
    Continuous (freq F (X := X) (A := A)) := by
  let := Ranked.metricSpace ((F.slot X).Cut A)
  let Y : Shape K := ⟨.high, X.thick⟩
  let := Ranked.metricSpace ((F.slot Y).Cut A)
  have m : Y.Starts X := .refl X
  let p := (F.crop m).lip A
  have e (x : (F.slot X).Cut A) : freq F x = Y.mass * rk (p x) := by
    rw [← Surface.len, s.len_eq]
    exact Side.high.mass_congr ((s.occ_crop m x).mono fun _ he ↦ (he rfl).symm)
  rw [funext e]
  exact (continuous_rk.comp p.continuous).const_mul _

theorem freq_mod (s : F.SlotLaw) (x y : (F.slot X).Cut A) :
    freq F (x ⊔ y) + freq F (x ⊓ y) = freq F x + freq F y := by
  have e : (F.occ (x ⊓ y) + F.occ (x ⊔ y) : Profile K.G) =ᵐ[K.κ]
      (F.occ x + F.occ y : Profile K.G) := s.occ_mod x y
  have h := Side.high.mass_congr e
  rw [Side.mass_add, Side.mass_add] at h
  exact (add_comm ..).trans h

namespace Stage

variable (g : Stage P D)
include g

theorem freq_read (T : Twist b A) (z : (F.slot X).Cut A) :
    (k.occ T.bundle X.thick (D.read z)).moment = freq F z :=
  Side.high.mass_congr (g.occ_twist T z)

theorem intercept_eq (T : Twist b A) (z : (F.slot X).Cut A) :
    price D T z - ↑(X.thick.mass * freq F z : ℝ) = k.xi T.bundle X.thick (D.read z) := by
  rw [price, edge, g.freq_read, EReal.add_sub_cancel_right]

theorem freq_st (X : Shape K) (d : S.Cut A) :
    freq F ((F.slot X).st d) = rk d * X.thick.moment := by
  let c : ℝ≥0 := ⟨rk d, rk_nonneg d⟩
  have ho := g.slot.occ_reduce X (F.board.st d)
  rw [Beam.cut_st, F.board.rk_st, g.slot.board_rank, one_mul] at ho
  have hz : F.occ ((F.slot X).st d) =ᵐ[K.κ] (c • X.thick : Profile K.G) := ho
  exact (Side.high.mass_congr hz).trans (Side.high.mass_smul ..)

variable (hn : T.bundle.Neutral)
include hn

theorem xi_into (m : Y.Starts X) (hY : Y.Regular) (y : (F.slot Y).Cut A) :
    k.xi T.bundle X.thick (D.read (F.into m y)) = k.xi T.bundle Y.thick (D.read y) := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  rw [← g.laws.xi_widen hn hY m (g.read_twist T y)]
  exact g.laws.xi_congr (g.read_twist T _) (g.laws.read_widen m (g.read_twist T y)) hw
    (g.deck.read_into m hw y)

variable (hX : X.Regular)
include hX

theorem price_nonneg [NeutralTensor R] (x : (F.slot X).Cut A) : 0 ≤ price D T x :=
  g.laws.edge_nonneg hn hX (g.read_twist T x)

theorem price_st (d : S.Cut A) (hd : T.bundle.Clear (b.trait d)) :
    price D T ((F.slot X).st d) = ↑(rk d * X.energy : ℝ) := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  have he := g.laws.xi_congr (g.read_twist T _)
    (g.laws.draw T.bundle X.thick (toDual (b.trait d))) hw
    (g.deck.read_st hw d)
  have e : rk (toDual (b.trait d) : T.bundle.Cutᵒᵈ) = rk d := Seat.rk_trait_dual g.mount d
  rw [price, edge, g.freq_read, g.freq_st, he,
    g.laws.xi_draw (X := toDual (b.trait d)) _ hn hX hd, e, ← EReal.coe_add]
  unfold Shape.energy
  congr 1
  ring

theorem price_top : price D T (⊤ : (F.slot X).Cut A) = ↑X.energy := by
  rw [← (F.slot X).st_top, g.price_st hn hX, S.rk_top, S.rank_eq, one_mul]
  rw [g.mount.top]
  exact Bundle.d_bot _

theorem price_bot : price D T (⊥ : (F.slot X).Cut A) = 0 := by
  rw [← (F.slot X).st_bot, g.price_st hn hX, rk_bot, zero_mul, EReal.coe_zero]
  rw [g.mount.bot]
  show T.bundle.d ⊤ = 0
  rw [Bundle.d_top, hn.deg, EReal.coe_zero]

theorem price_add {w : ℝ} (hw : X.thick.mass < w) (z : (F.slot X).Cut A) :
    k.ht T.bundle w (D.read z w) =
      price D T z + ↑((w - X.thick.mass) * freq F z : ℝ) := by
  rw [g.laws.affine _ hn hX (g.read_twist T z) hw, price, edge, g.freq_read,
    add_assoc, ← EReal.coe_add, ← add_mul, add_sub_cancel]

theorem price_degree [Compatible R] :
    ∃ E : Degree ((F.slot X).Cut A), ∀ z, -E z = price D T z := by
  let w := X.thick.mass + 1
  have hw : X.thick.mass < w := lt_add_one _
  suffices ∃ E : Degree ((F.slot X).Cut A), ∀ z, E z = -price D T z from
    this.imp fun E h z ↦ by rw [h, neg_neg]
  apply Socket.exists_degree
    (D := (k.ET T.bundle w).degree) (f := fun z ↦ (D.read z w).ofDual) (r := freq F)
  · rw [g.price_bot hn hX, neg_zero]
  · rw [g.price_top hn hX, ← EReal.coe_neg]
    exact EReal.coe_ne_bot _
  · exact fun z ↦ (EReal.neg_le_neg_iff.mpr (g.price_nonneg hn hX z)).trans (by simp)
  · intro x y; rw [g.deck.read_sup_apply]; rfl
  · intro x y; rw [g.deck.read_inf_apply]; rfl
  · exact freq_mod g.slot
  · let := Ranked.metricSpace ((F.slot X).Cut A)
    exact continuous_ofDual.comp (g.deck.continuous_read_apply g.slot w)
  · exact freq_continuous g.slot
  · intro z
    rw [Bundle.degree_apply, ← neg_neg ((k.ET _ _).d _), ← ht, g.price_add hn hX hw,
      show w - X.thick.mass = 1 from add_sub_cancel_left _ _, one_mul,
      EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
      EReal.sub_add_cancel]

omit hn hX in
private theorem clear_st {C : R.Bundle} {x} (hx : C.Clear x) {w} (hw : 0 ≤ w) :
    (k.ET C w).Clear (k.st C w (toDual x)).ofDual := by
  change C.d x = 0 at hx
  have hr : C.Rational x := Bundle.d_ne_bot.mp (hx ▸ EReal.zero_ne_bot)
  rw [Bundle.Clear, st, ofDual_toDual, ofDual_toDual, ← Sb.top_tensor,
    Bundle.d_tensor ((k.t.T w).rational_top) hr, hx, Bundle.d_top,
    (g.laws.phase.tape.neutral hw).deg, EReal.coe_zero, zero_mul, zero_mul, add_zero]

/-- Price can only decrease by intersecting with a static rectangle
clear in the twist. Use the entire static cylinder as a clear cut at
each broad width; intersecting the read with that cylinder is the
same as intersecting with the rectangle. -/
theorem price_inf_st [Compatible R]
    (d : S.Cut A) (hd : T.bundle.Clear (b.trait d)) (x : (F.slot X).Cut A) :
    price D T (x ⊓ (F.slot X).st d) ≤ price D T x := by
  apply le_of_tendsto_of_tendsto (g.laws.ht_tendsto_edge hn hX (g.read_twist T _))
    (g.laws.ht_tendsto_edge hn hX (g.read_twist T _))
  filter_upwards [self_mem_nhdsWithin] with w (hw : X.thick.mass < w)
  let Z := k.ET T.bundle w
  let y := k.st T.bundle w (toDual (b.trait d))
  let u : k.Ecut T.bundle w := D.read x w
  have hz : D.read (x ⊓ (F.slot X).st d) w = u ⊓ y := by
    have hw' : (Side.low.form X.thick).mass < w := hw
    rw [g.deck.read_inf_apply, g.deck.read_st hw', draw, ← inf_assoc,
      inf_eq_left.mpr ((g.deck.normal x).read.le_slot hw')]
    rfl
  rw [hz]
  apply EReal.neg_le_neg_iff.mpr
  have hw0 := (Side.low.mass_nonneg X.thick).trans hw.le
  have neut : Z.Neutral := (g.laws.phase.tape.neutral hw0).tensor hn
  have hy : Z.degree y.ofDual = 0 := g.clear_st hd hw0
  calc
    _ = Z.degree u.ofDual + Z.degree y.ofDual := by rw [hy, add_zero]; rfl
    _ ≤ Z.degree (u.ofDual ⊔ y.ofDual) + Z.degree (u.ofDual ⊓ y.ofDual) :=
      Z.degree.supermod ..
    _ ≤ _ := add_le_of_nonpos_right (neut.nonpos _)

end Stage
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Twist
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Edge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps

/-!
# Edge bill and a drive in session

Charge for specialization gains at lenses, and record the
identifications of slot readings with reactions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Arith Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {k : Seat R K}
  {S : Static} {b : MountOp S R} {F : Surface K S}
  {D : LowDeck k b F} {A : Alphabet} {T : Frame (b.r.tile A).gen}
  {L X Y : Shape K} {P : k.Peeler}
  {x : (F.slot L).Cut A} {B : k.Ink T.bundle} {r : (F.slot X).Flag A} {w : ℝ}

namespace Coil

variable (c : D.Coil T)
include c

theorem edge_nonneg [NeutralTensor R] (reg : K.Regular X.thick) (u : (F.slot X).Cut A) :
    0 ≤ D.edgeBill T u :=
  c.laws.edge_nonneg c.neutral reg (c.read u)

theorem price (reg : K.Regular X.thick) (hw : X.thick.mass < w) (u : (F.slot X).Cut A) :
    k.ht T.bundle w (D.read u w) =
      D.edgeBill T u + ↑((w - X.thick.mass) * (F.occ u).moment : ℝ) := by
  have e : (k.occ T.bundle X.thick (D.read u)).moment = (F.occ u).moment :=
    Side.high.mass_congr (c.occ u)
  rw [c.laws.affine _ c.neutral reg (c.read u) hw, edgeBill, edge, e,
    add_assoc, ← EReal.coe_add, sub_mul, add_sub_cancel]

theorem charges (reg : K.Regular X.thick)
    {ι : Type} [Fintype ι] (d : ι → Shot)
    (Y : ι → Shape K) (h : Shot.Star d X Y)
    (x y : (F.slot X).Cut A) :
    D.edgeBill T (x ⊔ y) + D.edgeBill T (x ⊓ y) +
        ↑(∑ i, (d i).area X (Y i) * (F.left (d i) X (Y i)).gain x y : ℝ)
      ≤ D.edgeBill T x + D.edgeBill T y := by
  obtain ⟨v, hv, h'⟩ := ((eventually_gt_atTop X.thick.mass).and
    (eventually_all.mpr fun i => c.exp.gain c.laws.toValid c.deck (h.on i) x y)).exists
  obtain ⟨t, ht⟩ := (eventually_all.mpr h').exists
  have le := c.pays h t _ _ _ ht
  have eq (x y : (F.slot X).Cut A) :
      k.ht T.bundle v (D.read x v) + k.ht T.bundle v (D.read y v) =
      D.edgeBill T x + D.edgeBill T y +
        ↑((v - X.thick.mass) * Side.high.mass (F.occ x + F.occ y) : ℝ) := by
    rw [Side.mass_add, mul_add, EReal.coe_add, c.price reg hv, c.price reg hv, add_add_add_comm]
    rfl
  have e : Side.high.mass (F.occ (x ⊓ y) + F.occ (x ⊔ y)) =
      Side.high.mass (F.occ x + F.occ y) :=
    Side.high.mass_congr (c.slot.occ_mod x y)
  rw [← c.deck.read_sup_apply, ← c.deck.read_inf_apply, eq, eq, add_comm (F.occ (x ⊔ y)), e,
    add_right_comm, (EReal.addLECancellable_coe _).add_le_add_iff_right] at le
  exact le

theorem occ_same (u : (F.slot X).Cut A) {Y : k.Ink T.bundle} (y : k.Read T.bundle X.thick Y)
    (e : k.Same T.bundle (D.read u) Y) :
    k.occ T.bundle X.thick (D.read u) =ᵐ[K.κ] k.occ T.bundle X.thick Y := by
  obtain ⟨w, hw, he⟩ := ((eventually_gt_atTop X.thick.mass).and e).exists
  exact c.laws.occ_congr (c.read u) y hw he

end Coil

structure Session (D : LowDeck k b F) (T : Frame (b.r.tile A).gen) (P : k.Peeler)
    {L : Shape K} (x : (F.slot L).Cut A) (B : k.Ink T.bundle) : Prop extends D.Coil T where
  drive : P.Drive T.bundle L.thick B
  match_drive : k.Same T.bundle (D.read x) B
  signal : SignalLaw P T.bundle L.thick B

namespace Session

variable (a : D.Session T P x B)
include a

theorem active (hw : L.thick.mass < w) : D.read x w = B w :=
  a.laws.above_eq_of_same (C := T.bundle) le_rfl (a.read x) a.drive.read a.match_drive hw

theorem paid (hw : L.thick.mass < w) : k.ht T.bundle w (B w) ≠ ⊤ := by
  rw [a.laws.affine _ a.neutral a.drive.regular a.drive.read hw]
  exact EReal.add_ne_top a.drive.finite (EReal.coe_ne_top _)

theorem wood_nonneg [NeutralTensor R] : 0 ≤ D.wood T x :=
  add_nonneg (a.edge_nonneg a.drive.regular x) (EReal.coe_nonneg.mpr
    (mul_nonneg (Side.high.mass_nonneg _) (Side.low.mass_nonneg L.thick)))

theorem wood_bound : k.deficit T.bundle L.thick B ≤ D.wood T x := by
  have h : (k.occ T.bundle L.thick B).mass ≤ L.thick.mass :=
    Side.low.mass_mono <|
      ((a.occ_same x a.drive.read a.match_drive).symm.trans (a.occ x)).le.trans (a.slot.occ_le x)
  rw [deficit, wood, edgeBill, edge, a.laws.xi_same (a.read x) a.drive.read a.match_drive,
    add_assoc, ← EReal.coe_add]
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
  exact (mul_le_mul_of_nonneg_left h (Side.high.mass_nonneg _)).trans <|
    le_add_of_nonneg_left (mul_nonneg (Side.low.mass_nonneg L.thick) (Side.high.mass_nonneg _))

theorem cash : ↑((k.deficit T.bundle L.thick B).toReal) ≤ D.wood T x := by
  convert a.wood_bound using 1
  exact EReal.coe_toReal
    (EReal.add_ne_top a.drive.finite (EReal.coe_ne_top _))
    (EReal.add_ne_bot_iff.mpr ⟨k.xi_ne_bot _ _ _, EReal.coe_ne_bot _⟩)

variable (hr : D.Replies T L B X r)
include hr

theorem reaction : ReactionLaw P T.bundle L.thick B X.thick :=
  a.signal.reaction hr.payload

theorem lift (t : ℝ) (hw : X.thick.mass < w) :
    D.read (r.ge t) w = k.react T.bundle B X.thick t w :=
  a.laws.above_eq_of_same (C := T.bundle) le_rfl (a.read _) ((a.reaction hr).read t) (hr.match_ge t) hw

/-- Unfilled fraction of the signal; value of all reaction marginals. -/
def weight (a : D.Session T P x B) (t : ℝ) : NNReal :=
  ⟨T.bundle.rank - k.kappa T.bundle B t,
    sub_nonneg.mpr <| (a.signal.mono (le_max_left t (L.thick.moment + 1))).trans_eq <|
      a.signal.late ((lt_add_one _).trans_le (le_max_right ..))⟩

theorem uni (t : ℝ) :
    k.occ T.bundle X.thick (k.react T.bundle B X.thick t) =ᵐ[K.κ]
      (a.weight t • X.thick : Profile _) :=
  (a.reaction hr).uniform t

theorem occ_ge (t : ℝ) :
    F.occ (r.ge t) =ᵐ[K.κ] (a.weight t • X.thick : Profile _) :=
  (a.occ _).symm.trans <| (a.occ_same _ ((a.reaction hr).read t)
    (hr.match_ge t)).trans (a.uni hr t)

theorem at_edge (t : ℝ) :
    k.deficit T.bundle X.thick (k.react T.bundle B X.thick t) = D.edgeBill T (r.ge t) := by
  rw [deficit, edgeBill, edge, a.laws.xi_same (a.read _) ((a.reaction hr).read t) (hr.match_ge t)]
  congr 2
  have h (s : Side) := (s.mass_congr (a.uni hr t)).trans (s.mass_smul ..)
  have g := (Side.high.mass_congr
    (a.occ_same _ ((a.reaction hr).read t) (hr.match_ge t))).trans (h .high)
  specialize h .low
  simp only [Side.mass] at h g
  rw [h, g]
  ring

end Session
end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

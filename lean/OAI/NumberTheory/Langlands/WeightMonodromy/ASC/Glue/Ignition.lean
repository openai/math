module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Carry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps

/-!
# Ignition: the pure response on any table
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

open scoped Ac

/-- Neutral and rationally reachable from the tile by a span. -/
structure Ready (T : Twist b A) : Prop where
  neutral : T.bundle.Neutral
  span : ∃ (M : R.Bundle) (l : Mor M.obj (b.r.tile A).obj) (r : Mor M.obj T.bundle.obj),
    (M.map (b.r.tile A) l).IsIso ∧
    M.map T.bundle r = M.map (b.r.tile A) l

theorem Ready.rational (h : Ready T) (E : R.Bundle) (x)
    (hx : (E.tensor (b.r.tile A)).Rational x) : (E.tensor T.bundle).Rational x := by
  obtain ⟨M,l,r,hl,e⟩ := h.span
  have hr := (hx.pull (E.tensor M) (E.obj ◁ₐ l)).push (E.tensor T.bundle) (E.obj ◁ₐ r)
  have he : (E.gen ◁ₐ M.map (b.r.tile A) l).Epic :=
    ((tLeft E.gen).map_isIso hl).epic
  rw [Bundle.map_tensor, Bundle.map_tensor, Bundle.map_aid, e, he.push_pull] at hr
  exact hr

theorem Ready.finite (h : Ready T) {w} {x : k.Ecut (b.r.tile A) w}
    (hx : k.ht (b.r.tile A) w x ≠ ⊤) : k.ht T.bundle w x ≠ ⊤ := by
  rw [ht, Ne, EReal.neg_eq_top_iff] at hx ⊢
  exact Bundle.d_ne_bot.mpr (h.rational _ _ (Bundle.d_ne_bot.mp hx))

abbrev answer (D : LowDeck k b F) (T : Twist b A)
    (z : (F.slot X).Cut A) (Y : Shape K) : (F.slot Y).Flag A :=
  response D T (D.read z) Y

structure Fires (P : k.Peeler) (D : LowDeck k b F) (T : Twist b A)
    (z : (F.slot X).Cut A) : Prop where
  drive : P.Drive T.bundle X.thick (D.read z)
  signal : SignalLaw P T.bundle X.thick (D.read z)
  answers {Y : Shape K} : Payload K X.thick Y.thick →
    Answers D T (D.read z) (answer D T z Y)

namespace Stage

variable (g : Stage P D)
include g

theorem finite_twist (h : Ready T) (hx : X.Regular)
    (z : (F.slot X).Cut A) (hz : F.xi z ≠ ⊤) :
    k.xi T.bundle X.thick (D.read z) ≠ ⊤ := by
  dsimp only [Seat.xi]
  rw [sub_eq_add_neg, ← EReal.coe_neg]
  refine EReal.add_ne_top (h.finite ?_) (EReal.coe_ne_top _)
  rw [g.deck.ht_read hx (show X.thick.mass < _ from lt_add_one _)]
  exact EReal.add_ne_top hz (EReal.coe_ne_top _)

variable [Ambient R] [Full R] [Trimmed R] [PeelAPI] [ResponseAPI]

theorem fires {z : (F.slot X).Cut A} (hd : P.Drive T.bundle X.thick (D.read z)) :
    Fires P D T z := by
  have hs := ResponseAPI.signal g.laws.toValid g.peeler
    (fun f f' _ _ ↦ g.energy.add f f') hd
  exact ⟨hd, hs, fun h ↦ g.responds hs h⟩

theorem ignite (h : Ready T) {ι : Type} [Fintype ι] (U : Grid X ι)
    (d : ι → S.Flag A) : Fires P D T (U.table F d) :=
  g.fires
    ⟨h.neutral, U.regular, g.read_twist T _,
      g.finite_twist h U.regular _ (U.finite g.slot g.energy d),
      fun he hle ↦ g.table_carries_self T he hle U d⟩

end Stage
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

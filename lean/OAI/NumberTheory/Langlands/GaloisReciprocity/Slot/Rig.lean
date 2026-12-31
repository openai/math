module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Turn
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Reverse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Laws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Pins by turning around

Use the unused coefficient slot from a margin to reach across a slot.
The raw source of the pin is a reversed thin-jet object.

`Rig` collects the fixed settings: a reversal to the arithmetic in
which jet theory is applied, prime, and width. Width plays three roles:
both widths in the jet, and width for reading tape content. We do
not require each frame mass to fit in it. We only apply jet theory
with an auxiliary frame of mass smaller than the width.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open FundamentalCurve

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {t : Terrain} {L : ℝ}

structure Rig (t : Terrain) (P : PrimePlaces R) (Q : PrimePlaces S) (L : ℝ) where
  rev : Reversal R S
  reflects (p) : rev.Reflects (P.place p) (Q.place p)
  places : Q.Valid
  ready {A : ETape P L} : A.Valid → Fuse.Ready (A.rev rev Q)
  u : ℝ
  pos : 0 < u
  q : Nat.Primes

namespace Rig

variable (r : Rig t P Q L) {A A' B B' : ETape P L} {D E X X' Y Y' Z : t.Frame L}

abbrev dual (A : ETape P L) := A.rev r.rev Q

abbrev pad (A B : ETape P L) (X : t.Frame L) (w : ℝ) :=
  ((r.dual B).T r.u).tensor ((r.dual A).S X w)

abbrev jet (A B) (D X : t.Frame L) :=
  Fuse.Q (r.dual A) (r.dual B) D X r.u r.u

/-- The injection seen on the jet side. -/
def raw (A B) (D X : t.Frame L) :=
  ((r.dual B).T r.u).obj ◁ₐ (r.dual A).radS r.q X 0 r.u ≫ₐ
  Fuse.q (r.dual A) (r.dual B) D X r.u r.u

abbrev tr (A B) (D E X Y : t.Frame L) :=
  Fuse.tr (r.dual A) (r.dual B) D E X Y r.u r.u

abbrev src (A B) (D X : t.Frame L) :=
  Turn.back r.rev (r.jet A B D X)

abbrev dst (A B : ETape P L) (X : t.Frame L) :
    Turn r.rev ((B.T r.u).tensor (A.S X 0)) (r.pad A B X 0) :=
  Turn.pair r.rev (B.T r.u) (A.S X 0)

abbrev wire : Wire t P L r.u where
  pin A B D X := {
    Q := _
    k := (r.src A B D X).lift (r.dst A B X) (r.raw A B D X)
  }
  link A B D E X Y := (r.src A B D X).lift (r.src B A E Y) (r.tr A B D E X Y)

lemma turn_k :
    (r.src A B D X).mor (r.dst A B X) (r.wire.pin A B D X).k = r.raw A B D X :=
  Turn.mor_lift ..

lemma turn_link :
    (r.src A B D X).mor (r.src B A E Y) (r.wire.link A B D E X Y) = r.tr A B D E X Y :=
  Turn.mor_lift ..

lemma mem_uses (A : ETape P L) (p) : p ∈ (r.dual A).uses := Set.mem_univ _

lemma valid (hA : A.Valid) : (r.dual A).Valid := (r.ready hA).valid

lemma slot_deg (A : ETape P L) (X : t.Frame L) :
    ((r.dual A).S X r.u).deg = -(A.S X r.u).deg :=
  r.rev.deg_bundle _

lemma slot_rank (A : ETape P L) (X : t.Frame L) (w : ℝ) :
    ((r.dual A).S X w).rank = (A.S X w).rank :=
  r.rev.rank_bundle _

structure Setup (A B : ETape P L) (D E X Y : t.Frame L) : Prop where
  left : A.Valid
  right : B.Valid
  d : D.val.mass < r.u
  e : E.val.mass < r.u
  dual : Fuse.DualLe D.val E
  margin : Fuse.Margin X.val D Y

variable [Ambient S] [IsDense S] [Fuse.BridgeAPI]

lemma sheet (hA : A.Valid) (hB : B.Valid) (D : t.Frame L) :
    Fuse.SheetLaws (r.dual A) (r.dual B) D :=
  Fuse.BridgeAPI.sheet (r.ready hA) (r.ready hB) _

lemma pin_good (hA : A.Valid) (hB : B.Valid) (hd : D.val.mass < r.u) (X : t.Frame L) :
    r.wire.PinGood A B D X := by
  have sh := r.sheet hA hB D
  constructor
  · rw [Pin.kG, (r.src A B D X).monic_iff (r.dst A B X), r.turn_k, raw]
    rw [Bundle.map_seq _ (r.pad A B X r.u)]
    rw [Bundle.map_tensor, Bundle.map_aid]
    refine Mor.Epic.seq ?_ (Bundle.epic_map _ _ (sh.q_epi _ _ hd))
    exact (S.exact_leftG _).map_epic ((r.valid hA).radSG_iso (r.mem_uses _ _) X r.pos.le).epic
  · refine (r.src A B D X).rank.symm.trans ((sh.rank X _ hd).trans ?_)
    rw [r.slot_rank, hA.rankS]
    rfl
  · apply neg_inj.mp
    refine (r.src A B D X).deg.symm.trans ?_
    rw [jet, sh.deg _ _ hd, r.slot_deg, r.slot_deg]
    simp only [Fuse.m, dual, ETape.rev_mult]
    ring

variable {r} (h : r.Setup A B D E X Y)

namespace Setup
include h

omit [Ambient S] [IsDense S] [Fuse.BridgeAPI] in
lemma ready_left : Fuse.Ready (r.dual A) := r.ready h.left
omit [Ambient S] [IsDense S] [Fuse.BridgeAPI] in
lemma ready_right : Fuse.Ready (r.dual B) := r.ready h.right

lemma mix_laws : Fuse.MixLaws (r.dual A) (r.dual B) D :=
  Fuse.BridgeAPI.mix h.ready_left h.ready_right _

lemma tr_laws : Fuse.TrLaws (r.dual A) (r.dual B) D E :=
  Fuse.BridgeAPI.tr h.ready_left h.ready_right h.dual

end Setup

end Rig

lemma Buffer.margin {D X Y : t.Frame L} (h : Buffer X D Y) : Fuse.Margin X.val D Y :=
  ⟨h.1,h.2.1,h.2.2⟩

lemma Next.dual {D E : t.Frame L} (h : Next D E) : Fuse.DualLe D.val E :=
  ⟨h.1,h.2.1,h.2.2⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Leaf.Profit
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Customers
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Slices
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Leaf.Wages

/-!
# Folding economic facts into the calendar
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology
open Pillar (Annual)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Set (Offset S.n F)} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
variable {R : Turret} {u : e.O.Sale}

namespace Leaf

structure Reserve (w : Leaf r e R) (Q : Floor r h e) (u : e.O.Sale) : Prop where
  usable : e.Usable u
  bid {j B} : w.Applicant j B → (w.calendar Q u).Bid j B
  charged {j B} : w.Applicant j B → (w.calendar Q u).Charged j B
  dribble {j B} : w.Applicant j B → (w.calendar Q u).Dribble j B
  matched {k A j B C} : w.Mates k A j B C → (w.calendar Q u).Matched k A j B C
  glazed {k A j B C a} : w.Mates k A j B C → u.reprice.Live (w.pigment k A) a →
    (w.calendar Q u).Glazed k A j B C a

namespace Reserve

variable {Q : Floor r h e} {w : Leaf r e R}
variable (pays : w.Reserve Q u) (q : Q.Basic) (slack : Slack r)
variable [PrintingKit]

include pays q slack

theorem reliable : (w.calendar Q u).Reliable where
  toSetup := w.setup q pays.usable
  post post := by
    have a := applicant_post slack post
    refine ⟨pays.bid a, ?_, pays.charged a, pays.dribble a⟩
    obtain ⟨x, mark⟩ := post.mark
    exact w.pledged q _
      ((Slices.ord (zero_le_one.trans slack.pad.le) slack.pad slack.trim mark).mono
        fun _ m => ⟨x,m⟩)
  matched A B C later := by
    obtain ⟨x,m⟩ := A.mark
    exact pays.matched ⟨applicant_post slack A, applicant_post slack B,
      applicant_post slack C, _, x, m, later⟩

theorem profit [CouponKit.{0}] : w.Profit Q u where
  usable := pays.usable
  reliable := pays.reliable q slack
  valid :=
    (CouponKit.outcomes (w.setup q pays.usable)).valid (pays.reliable q slack)
  bid := pays.bid
  heats {j B} hb k A C _ post c later := by
    obtain ⟨x,m⟩ := post.mark
    have mate : w.Mates k A j B C :=
      ⟨applicant_post slack post, hb, applicant_post slack c, _, x, m, later⟩
    refine ⟨pays.matched mate, fun a ha => ?_⟩
    exact (CouponKit.outcomes (w.setup q pays.usable)).flame
      (pays.charged mate.left) (pays.charged hb) ha (pays.glazed mate ha)

end Reserve
end Leaf
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry

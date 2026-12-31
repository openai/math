module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Leaf.Profit
import OAI.NumberTheory.Langlands.LatticeModifications.CubeIssue

/-!
# Issuing against sticker prices

One spark for each price cut in each bench,
independent in particular of the sale and of picker choices.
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

section
variable {B : Bench} {L : Lamp B} {Y : B.N}

def Wants (h : Holder L) (c : h.c.Cut Y) (x : Spigot Y) : Prop :=
  B.rank x.carrier = 1 ∧
    (Sleeve h → h.sal c → Tenant (g := h.gear) h.shelf (tUnit _) (h.c.wr c (tUnit _)) x)

theorem exists_emit (h : Holder L) (c : h.c.Cut Y) : ∃ x, Wants h c x := by
  by_cases hw : Sleeve h ∧ h.sal c
  · obtain ⟨x,rx⟩ := Mirror.Shop.issue hw.1.stock.ready
      ((hw.1.valid.rank _).trans B.rank_unit) (h.shelf.wr hw.2 _)
    exact ⟨x, (hw.1.valid.rank _).symm.trans rx.dives.rank, fun _ _ => rx⟩
  · exact ⟨⟨tUnit _, 0⟩, B.rank_unit, fun a b => (hw ⟨a,b⟩).elim⟩

/-- Workers issued from a price cut. -/
def emit (h : Holder L) (c : h.c.Cut Y) : Spigot Y := (exists_emit h c).choose

lemma wants_emit (h : Holder L) (c : h.c.Cut Y) : Wants h c (emit h c) :=
  (exists_emit h c).choose_spec

end

namespace Leaf.Profit
variable {Q : Floor r h e} {w : Leaf r e R}
variable {j : R.Aperture} {Y : R.Year I → Tokens}
  {x : Pillar.Button (R.machine M) Y} {b : e.O.Fee}
variable [CouponKit.{0}]

lemma voucher (pays : w.Profit Q u)
    (a : w.Applicant j Y) (live : u.reprice.Live (w.pigment j Y) b)
    (coup : (w.calendar Q u).Coupon j Y b x) :
    (w.annual Q u).Voucher x u.reprice.native j (w.pigment j Y) b := by
  have out := CouponKit.outcomes pays.reliable.toSetup
  have bid := pays.bid a
  have heat := pays.heats a
  refine ⟨out.earns pays.reliable bid heat live coup, ?_⟩
  intro c hc le
  obtain ⟨y, beats, coupon⟩ := out.raise bid live.valid coup le hc.valid
  exact ⟨y, beats, out.earns pays.reliable bid heat hc coupon⟩

lemma emitted (pays : w.Profit Q u)
    (a : w.Applicant j Y) (live : u.reprice.Live (w.pigment j Y) b)
    (hx : ∀ᶠ y in (R.frame r.U).f, x y = emit (h y.2) ((w.panel Q j b).on Y y)) :
    (w.annual Q u).Voucher x u.reprice.native j (w.pigment j Y) b := by
  apply pays.voucher a live
  have out := CouponKit.outcomes pays.reliable.toSetup
  apply out.full (F := fun _ => tUnit _) (pays.bid a) live.valid
  filter_upwards [pays.reliable.sleeve, (pays.bid a).sal b live.valid, hx] with y sleeve sal eq
  rw [eq]
  exact (wants_emit ..).2 sleeve sal

end Leaf.Profit
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry

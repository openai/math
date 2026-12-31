module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Settled
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearPrint
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Postage
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Pairing wheel receipts

Mixed word pairing with one unary fee. Badge-level blend on
each cat, hence settles up to the toll sum. Global ordinary
word only on the left; the right word need only yield a unary
page and fit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology



section
variable {I : Type}
variable {r r' : PIT.Station I} {m : I → Marker} {A B : I → Tokens}

private lemma joinSlots {A B : Tokens} :
    (A ∪ B).pay.slots = A.pay.slots ∪ B.pay.slots := by
  rw [Tokens.pay_union]
  exact Finset.image_union _ _

/-- Dial-agnostic pages. -/
lemma retunePage (a : PlainPage r A)
    (u : r.U = r'.U) (k : r.K = r'.K) (f : r.F = r'.F) :
    PlainPage r' A where
  toAllowed := u ▸ k ▸ f ▸ a.toAllowed
  plain := u ▸ a.plain
  supports := u ▸ f ▸ a.supports
  slots := u ▸ f ▸ a.slots

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {prime : Nat.Primes} {l : S.Scope prime}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : PIT.Station I}

namespace Floor

variable {Q : Floor r h e} {d : Bool} {m : I → Marker} {A B C : I → Tokens}

lemma join (a : PaidPage r A m) (b : PlainPage (wing r s d) B) (fits : Fits r A m B) :
    PaidPage r (fun i => A i ∪ B i) m := by
  have sub : (wing r s d).F ⊆ r.F := r.F.onSlots_subset _
  exact {
    valid := (a.valid.and b.valid).mono fun _ v => Finset.union_subset v.1 v.2
    fits := (a.fits.and b.fits).mono fun _ v => v.1.union (v.2.enlarge sub)
    plain := (a.plain.and b.plain).mono fun _ v => v.1.union v.2
    supports := ((a.supports.and b.supports).and fits.disj).mono fun _ v =>
      (Tokens.width_union v.2).symm ▸ v.1.1.add (v.1.2.mono sub)
    slots := (a.slots.and b.slots).mono fun _ v => by
      rw [joinSlots,v.1,v.2,Finset.union_eq_left.mpr (Face.slots_mono sub)]
    marked := (a.marked.and fits.before).mono fun _ v => ⟨v.1.1.union v.2,v.1.2⟩
  }

namespace Paid
variable (p : Q.Paid)
include p

lemma product {x y} :
    h.Shows r.U (enclose C ((Q.tag x).on A)
      (((Q.uni d).panel Q.D.epoch y).on B))
      (fun i => (Q.screen x).product ((Q.unary d).annual.plate 0 y) i (A i) (B i) (C i)) := by
  refine Holders.Shows.map ?_ (fun i => (M.book i).mul (A i) (B i) (C i))
  filter_upwards [p.sleeve, p.frames x A, p.frames_uni d y B] with i h l r
  refine ⟨h.valid,h.closed l.2.1 r.2.1,(h.rectangle l.2.1 r.2.1).trans ?_⟩
  rw [l.2.2,r.2.2]

variable [PrintingKit]

lemma cross (a : PlainPage r A) (b : PlainPage (wing r s d) B) (c : PlainPage r C)
    (cat : ∀ᶠ i in r.U.f, CatWords (A i) (B i) (C i)) :
    Cross Q.D.epoch Q.Z (Q.uni d) Q.Z (fun a b c => a = c ∧ b = e.loc d c) A B C where
  merges := p.printing.merges c cat (p.printing.frozen a) ((p.good d).printing.frozen b)
  blend := by
    filter_upwards [p.mixed d,p.printing.page a,(p.good d).printing.page b,p.printing.page c,
      cat] with i mix x y z e
    exact mix _ _ _ x y z e.pay

set_option backward.isDefEq.respectTransparency.types false in
lemma pairing (a : PaidPage r A m) (b : PlainPage (wing r s d) B) (fits : Fits r A m B)
    {x y z} (hx : SmallFee x) (hy : SmallFee y) (hz : SmallFee z) (le : z ≤ x + e.toll d y) :
    Settled r h m
      (fun i => (Q.screen x).product ((Q.unary d).annual.plate 0 y) i
        (A i) (B i) (A i ∪ B i))
      (fun i => (Q.screen z).cut i (A i ∪ B i)) := by
  have c := join a b fits
  have cross := p.cross a.toPlainPage b c.toPlainPage (fits.disj.mono fun _ t => ⟨t,rfl⟩)
  have u := p.uses a.toPlainPage
  have v := (p.good d).imprint.uses (p.good d).printing b
  have w := p.uses c.toPlainPage

  refine ⟨_,_, p.product (x := x) (y := y), p.frames z _, (p.affordable c).light ?_⟩
  exact cross.light u v w (u.panel hx) (v.panel hy) (w.panel hz)
    (by rintro _ _ t ⟨rfl,rfl⟩; exact le _)

end Paid
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry

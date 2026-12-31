module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Sealed.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Display
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearPrint
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.WarmYear

/-!
# Comparison at a unary toll

Entry charging and light estimates at each marked expenditure.
Via the almanac's merge theorem, compare charging a toll on the pair
with extending the unary panel by the spectator top panel.
The displayed-cut comparison gives exactly the fissure's plain agreement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}


namespace Floor

open Holders
variable {Q : Floor r h e} {A B : I → Tokens} {m : I → Marker}
  {a b : s.Pair → ℝ} {f : e.P.O.Fee}

namespace Basic
variable (q : Q.Basic)
include q

lemma small (hf : e.P.O.Valid f) : SmallFee f :=
  smallFee_valid q.eagle.province.sound q.eagle.province.no_credit hf

lemma toll (hf : e.P.O.Valid f) (d) : SmallFee (e.toll d f) :=
  (q.small hf).comp _

lemma frames (a) : h.Frames r.U (Q.tag a) (Q.screen a) :=
  Holders.frames q.valid (Q.Z.panel_sal Q.D.epoch a)

lemma frames_uni (d) (f) :
    h.Frames r.U ((Q.uni d).panel Q.D.epoch f) ((Q.unary d).annual.plate 0 f) :=
  Holders.frames q.valid ((Q.uni d).panel_sal Q.D.epoch f)

lemma free_uni (d) (f) (A : I → Tokens) :
    ∀ᶠ i in r.U.f, (L i).Free (((Q.unary d).annual.plate 0 f).cut i (A i)) := by
  filter_upwards [q.sleeve, q.frames_uni d f A] with i u ⟨_, x, y⟩
  rw [← y]
  exact u.free x

variable [PrintingKit]

lemma uses (z : PlainPage r A) : Q.Z.Uses Q.D.epoch Q.W A :=
  q.imprint.uses q.printing z

lemma charge (z : PlainPage r A) (ha : SmallFee a) :
    Q.Z.Charges Q.D.epoch A a ((Q.tag a).on A) :=
  (q.uses z).panel ha

lemma affordable (z : PaidPage r A m) :
    Affordable (Q.Z.coin r.U A) (h.cash r m) :=
  q.imprint.affordable q.printing z

set_option backward.isDefEq.respectTransparency.types false in
lemma light (z : PaidPage r A m) {P T}
    (p : Q.Z.Charges Q.D.epoch A a P) (t : Q.Z.Charges Q.D.epoch A b T)
    (g : b ≤ a) : (h.cash r m).Light P T :=
  p.anti t (q.uses z.toPlainPage) (q.affordable z) g

set_option backward.isDefEq.respectTransparency.types false in
lemma tag_anti (z : PaidPage r A m) (ha : SmallFee a) (hb : SmallFee b) (g : b ≤ a) :
    (h.cash r m).Light ((Q.tag a).on A) ((Q.tag b).on A) :=
  q.light z (q.charge z.toPlainPage ha) (q.charge z.toPlainPage hb) g

set_option backward.isDefEq.respectTransparency.types false in
lemma tag_zero (z : PaidPage r A m) :
    (h.cash r m).Light ⊤ ((Q.tag 0).on A) :=
  q.light z (q.uses z.toPlainPage).top (q.charge z.toPlainPage .zero) le_rfl

lemma screen_anti (w) (ha : SmallFee a) (hb : SmallFee b) (g : b ≤ a) :
    OrdLE r w (Q.screen a) (Q.screen b) :=
  fun A _ z => (q.frames a A).ble (q.frames b A) (q.tag_anti (.ord z) ha hb g)

lemma screen_zero (w) : OrdLE r w ⊤ (Q.screen 0) :=
  fun A _ z => (frames_top q.valid A).ble (q.frames 0 A) (q.tag_zero (.ord z))

end Basic

open Fissure

omit [Field F] [NumberField F] in
private lemma allocation {S T : Finset ℕ} (bi : Bisects r S T)
    {a b : Tokens} (ab : Allocated S a b) (fit : (a ∪ b).Fits r.F) :
    (a ∪ b).onSlots S = a ∧ (a ∪ b).onSlots T = b := by
  constructor
  · ext t
    simp only [Tokens.onSlots, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, ht⟩
      · exact h
      · exact (ab.passive _ h ht).elim
    · exact fun h => ⟨.inl h, ab.active _ h⟩
  · ext t
    simp only [Tokens.onSlots, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, ht⟩
      · exact (Finset.disjoint_left.mp bi.disjoint (ab.active _ h) ht).elim
      · exact h
    · intro h
      have k := bi.cover (fit.1 _ (Finset.mem_union.mpr (.inr h)))
      exact ⟨.inr h, (Finset.mem_union.mp k).resolve_left (ab.passive _ h)⟩

/-- Wheel pair at a single unary toll, charged on its slot only. -/
abbrev wingPair (Q : Floor r h e) (d : Bool) (f : e.P.O.Fee) : h.Panel :=
  h.pair {s.slot d} {s.slot (!d)} ((Q.uni d).panel Q.D.epoch f) ⊤

namespace Paid
variable (q : Q.Paid)
include q

lemma charge_wingPair [PrintingKit] (z : PlainPage r A)
    (hf : e.P.O.Valid f) (d) :
    Q.Z.Charges Q.D.epoch A (e.toll d f) ((Q.wingPair d f).on A) := by
  have ent := (q.print d).entry z
  have k : e.toll d f = Register.combined (Q.book d).l (Q.book d).r f 0 := by
    funext x
    exact (add_zero _).symm
  rw [k]
  exact ent.product (ent.west.panel (q.small hf)) ent.east.top

lemma shows_wingPair (f) {w d} (z : Intent r w {s.slot d} A B m) :
    h.Shows r.U ((Q.wingPair d f).on (crowd A B)) (fun i =>
      market L i (A i) (B i) (((Q.unary d).annual.plate 0 f).cut i (A i))) := by
  have g := ((q.frames_uni d f A).wr (fun i => M.V i (B i))).map
    (fun i => (M.book i).mul (A i) (B i) (crowd A B i))
  filter_upwards [g, z.alloc, z.mark.allowed.fits] with i hi ab fit
  dsimp only [wingPair, Panel.on]
  rw [pair_screen]
  obtain ⟨k, l⟩ := allocation (q.print d).slots ab fit
  unfold crowd
  rw [k, l]
  exact hi

lemma plain [PrintingKit] (w d) (hf : e.P.O.Valid f) :
    Plain r w {s.slot d} (Q.screen (e.toll d f)) ((Q.unary d).annual.plate 0 f) := by
  intro A B m z p
  have t : PaidPage r (crowd A B) m := .ord (x := w) ⟨z.mark, p⟩
  have src := q.frames (e.toll d f) (crowd A B)
  have tgt := q.shows_wingPair f z
  have x := q.charge t.toPlainPage (q.toll hf d)
  have y := q.charge_wingPair t.toPlainPage hf d
  exact ⟨q.free_uni d f A, src.ble tgt (q.light t x y le_rfl),
    tgt.ble src (q.light t y x le_rfl)⟩

lemma sealed [PrintingKit] (o : Q.Operating) (stable : Q.Stable) : Q.Sealed where
  stock := o.stock
  sale d w _ hf := ⟨stable.toll d hf _ _, q.plain w d hf⟩
  zero := q.screen_zero

end Paid
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry

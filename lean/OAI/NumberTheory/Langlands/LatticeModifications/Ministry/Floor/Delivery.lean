module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Trader
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Relabel
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Gates
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearPrint
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.WarmYear

/-!
# Depot receipts and currency
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p₀ : Nat.Primes} {l : S.Scope p₀}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

namespace Floor
namespace Relabel

variable {U : UFrame I} {g : I → Mirror.Gear} {X : Type*} {Y : Type*}
    {B : ∀ i, (g i).N}
    {f : X → Y} {x : Register U g X B} {y : Register U g Y B}

lemma pays (b : Relabel f x y) (a : Y → ℝ) (E) :
    y.Pays a E ↔ x.Pays (a ∘ f) E := by
  unfold Relabel at b
  subst y
  exact Epic.Crate.pays_retag (p := x.crate)
    (site := fun i => f ∘ (x.crate.stall i).tag) (.of_forall fun _ _ => rfl) _

lemma wr (b : Relabel f x y) (F) :
    Relabel f (x.wr F) (y.wr F) := by unfold Relabel at b ⊢; subst y; rfl

lemma cash (b : Relabel f x y) :
    x.crate.cash = y.crate.cash := by unfold Relabel at b; subst y; rfl

end Relabel

namespace Depots

variable {Q : Floor r h e} {d : Bool} {P : Province l} {u : Booklet h Q.b P.O.S}
  (p : Q.Paid)
  (z : Q.Depots d P u)
  {A : I → Tokens}


include z

lemma small {a} (ha : P.O.Valid a) : SmallFee a :=
  smallFee_valid z.good.sound z.good.debit ha

lemma uses [PrintingKit] (j : PlainPage (wing r s d) A) :
    u.Uses Q.D.epoch Q.W A :=
  z.good.imprint.uses z.good.printing j

lemma charges [PrintingKit] (j : PlainPage (wing r s d) A) {a} (ha : P.O.Valid a) :
    u.Charges Q.D.epoch A a (((Q.atProvince d P u).panel a).on A) :=
  (z.uses j).panel (z.small ha)

include p

lemma relabel (j : PlainPage (wing r s d) A) :
    ∀ᶠ i in r.U.f, Relabel (P.site _) ((Q.raw d).reg Q.D.epoch A i) (u.reg Q.D.epoch A i) :=
  j.slots.mono fun _ m => z.labels (m.trans (wing_slots p.slots d)) _

lemma coin (j : PlainPage (wing r s d) A) :
    ((Q.raw d).coin r.U A).unit =ᶠ[r.U.f] (u.coin r.U A).unit :=
  (z.relabel p j).mono fun i m => congrFun m.cash i

lemma affordable (j : PlainPage (wing r s d) A) :
    Affordable ((Q.raw d).coin r.U A) (u.coin r.U A) :=
  ⟨1, one_pos, (z.coin p j).mono fun _ m => by simpa only [one_mul] using m.le⟩

lemma affordable_rev (j : PlainPage (wing r s d) A) :
    Affordable (u.coin r.U A) ((Q.raw d).coin r.U A) :=
  ⟨1, one_pos, (z.coin p j).mono fun _ m => by simpa only [one_mul] using m.ge⟩


lemma raw_charge (j : PlainPage (wing r s d) A) {a E}
    (x : u.Charges Q.D.epoch A a E) :
    (Q.raw d).Charges Q.D.epoch A (a ∘ P.site s.q) E where
  small := x.small.comp _
  full := ((z.relabel p j).and x.full).mono fun _ ⟨r, F, f, s⟩ =>
    ⟨F, (r.full _ _).mp f, s⟩

lemma raw_charges [PrintingKit] (j : PlainPage (wing r s d) A) {a} (ha : P.O.Valid a) :
    (Q.raw d).Charges Q.D.epoch A (a ∘ P.site s.q)
      (((Q.atProvince d P u).panel a).on A) :=
  z.raw_charge p j (z.charges j ha)


lemma charge_of_raw (j : PlainPage (wing r s d) A) {a E}
    (ha : SmallFee a) (x : (Q.raw d).Charges Q.D.epoch A (a ∘ P.site s.q) E) :
    u.Charges Q.D.epoch A a E where
  small := ha
  full := ((z.relabel p j).and x.full).mono fun _ ⟨r, F, f, s⟩ =>
    ⟨F, (r.full _ _).mpr f, s⟩

lemma raw_pays (j : PlainPage (wing r s d) A) (a F U) :
    (Q.atProvince d P u).calendar.Pays 0 A a F U ↔
    (∀ᶠ t in r.U.f, ∃ E, (((Q.raw d).reg Q.D.epoch A t).wr F).Pays (a ∘ P.site s.q) E ∧
      ∀ᶠ i in (Q.year t).f, Sync (h.gears i).c.Cut (U i) (E i)) :=
  ⟨fun z' => ((z.relabel p j).and z').mono fun _ ⟨r, E, f, s⟩ =>
    ⟨E, ((r.wr F).pays a E).mp f, s⟩,
   fun z' => ((z.relabel p j).and z').mono fun _ ⟨r, E, f, s⟩ =>
    ⟨E, ((r.wr F).pays a E).mpr f, s⟩⟩


variable {P' : Province l} {u' : Booklet h Q.b P'.O.S}
variable [PrintingKit]

set_option backward.isDefEq.respectTransparency.types false in
/-- Coupon payments transfer between depots that see matching slot charges. -/
lemma coupon (z' : Q.Depots d P' u') (j : PlainPage (wing r s d) A)
    {a a'} (ha : P.O.Valid a) (ha' : P'.O.Valid a')
    (eq : a ∘ P.site s.q = a' ∘ P'.site s.q)
    {x} (old : (Q.atProvince d P u).Coupon A a x) :
    (Q.atProvince d P' u').Coupon A a' x := by
  obtain ⟨F, U, t, pay, c⟩ := old
  refine ⟨F, U, t, ?_, ?_⟩
  · rw [z'.raw_pays p j, ← eq]
    exact (z.raw_pays p j ..).mp pay
  have rk : RankOne M r.U F := (p.toBasic.valid.and t).mono fun i ⟨v, t⟩ =>
    (v.rank _).symm.trans t.rank
  have m := z.raw_charges p j ha
  rw [eq] at m
  have cmp := (z'.charges j ha').anti (z'.charge_of_raw p j (z'.small ha') m)
    (z'.uses j) (.refl _) le_rfl
  refine (Holders.light_wr p.toBasic.valid rk cmp).trans ?_
  exact ((z.affordable_rev p j).trans (z'.affordable p j)).light c

end Depots

variable [PrintingKit]
variable {Q : Floor r h e} {d : Bool}
variable {Y : I → Tokens} {x : Pillar.Button M Y}
    {δ : S.clock.Pigment → ℝ} {a : e.P.O.Fee}

lemma Bearer.hereditary (w : Q.Bearer d x δ a) (p : Q.Paid) (b : Q.Bonus) :
    Q.Hereditary d x δ a := by
  intro P u z sound c h eq
  have y := b.depots p.toBasic d
  have py := y.coupon p z w.steady.toPlainPage w.valid h.valid eq.symm w.coupon
  have he : (Q.atProvince d P u).z Y = δ := w.color
  rw [← he]
  exact sound.license w.steady (he.symm ▸ h) py

lemma Agent.hereditary (w : Q.Agent d x δ a) (p : Q.Paid) (b : Q.Bonus) :
    Q.Hereditary d x δ a :=
  w.elim (·.hereditary p b) (fun ⟨_, k, h⟩ => k.hereditary h)

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry


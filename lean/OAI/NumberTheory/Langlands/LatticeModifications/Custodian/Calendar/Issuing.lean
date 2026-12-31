module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.Bidding
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Stock

/-!
# Year batteries and coupons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

namespace Calendar
variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {σ : Type}
variable {s : Station I} {O : Orchard σ} {H : Type} [AddCommGroup H]
  {S : Type*} {T J : Type} {q : Calendar s h O H S T J}
variable {k j : H} {A B C : I → Tokens} {m : I → Marker} {a b c : O.Fee}

open Budget

abbrev box (q : Calendar s h O H S T J) (j : H) (B : I → Tokens)
    (b : O.Fee) (F : Battery M) : h.Cuts (cell B F) :=
  (q.panel j b).withWr B F

abbrev Single (_ : Calendar s h O H S T J) (F : Battery M) :=
  Light (g := h.gears) s.U F

abbrev Leasing (q : Calendar s h O H S T J) {B : I → Tokens}
    (F : Battery M) (U : h.Cuts (cell B F)) (x : Button M B) :=
  Lease (Y := q.annual.wire B) (F := F) s.U (holders h) U x

abbrev trim (q : Calendar s h O H S T J) (B : I → Tokens) (F : Battery M) (t : T) :=
  Epic.Plate (q.gears t) (pair ((q.books t).v (q.tag B t)) (q.sliceBattery F t))

abbrev Trims (q : Calendar s h O H S T J) {B : I → Tokens} {F : Battery M}
    (t : T) (U : h.Cuts (cell B F)) (W : q.trim B F t) :=
  ∀ᶠ i in (q.v t).f, Sync (q.gears t i).c.Cut (U (q.when_ t i)) (W i)


variable {F : Battery M} {U : h.Cuts (cell B F)} {x : Button M B}

lemma Setup.slice (z : q.Setup) (hf : q.Single F) :
    ∀ᶠ t in q.u.f, Light (q.v t) (q.sliceBattery F t) :=
  z.year.mp hf


lemma Setup.stock (z : q.Setup) : ∀ᶠ i in s.U.f, Stock (holders h i) :=
  z.sleeve.mono fun _ l => l.stock

lemma Setup.issue (z : q.Setup) (hf : q.Single F) (sal : ∀ᶠ i in s.U.f, (h i).sal (U i)) :
    ∃ x, q.Leasing F U x :=
  issueAE z.stock hf sal

lemma Setup.beats (z : q.Setup) {V y} (l : q.Leasing F U x) (l' : q.Leasing (B := B) F V y)
    (le : ∀ᶠ i in s.U.f, V i ≤ U i) : q.annual.Beats x y := by
  filter_upwards [Lease.command l l' le, z.sleeve] with i cmd hl
  exact hl.beats (q.lit i) cmd

lemma Bid.salBox (D : q.Bid j B) (hb : O.Valid b) (F) :
    ∀ᶠ i in s.U.f, (h i).sal (q.box j B b F i) :=
  (D.sal _ hb).mono fun i hi => (h i).shelf.wr hi _

lemma Bid.trim (D : q.Bid j B) (U : h.Cuts (cell B F)) :
    ∀ᶠ t in q.u.f, ∃ W, q.Trims t U W := by
  filter_upwards [D.reads] with t d
  refine get_sync (fun i => (q.gears t i).c.Cut) (fun i => ⊤) (fun i => U (q.when_ t i)) ?_
  filter_upwards [d.page] with i e
  exact congrArg (· ⊗ₒ q.sliceBattery F t i) e

lemma Bid.boxPays (D : q.Bid j B) (z : q.Setup) (hb : O.Valid b) (hf : q.Single F)
    (le : ∀ᶠ i in s.U.f, U i ≤ q.box j B b F i) :
    q.Pays j B b F U := by
  filter_upwards [D.readout hb, D.trim U, z.slice hf, z.year.mp le]
  rintro t ⟨e⟩ ⟨W, hw⟩ light lt
  refine ⟨W, (e.full.pay.wr light).mono ?_, hw⟩
  filter_upwards [hw, lt, e.sync] with _ sync le sb using sync.le (sb.wr _) le

lemma Bid.anti_box (D : q.Bid j B) (z : q.Setup)
    (hb : O.Valid b) (hc : O.Valid c) (le : b ≤ c) (hf : q.Single F) :
    (q.coin B).pays (q.shortfall j B c F (q.box j B b F)) 0 := by
  apply payEq (D.anti z hb hc le)
  filter_upwards [hf] with i hi
  simpa only [hi, mul_one] using!
    ((h.gears i).c.gap_wr (q.price j B c i) (q.price j B b i) (F i)).symm

lemma Bid.coupon_box (D : q.Bid j B) (z : q.Setup) (hb : O.Valid b)
    (lease : q.Leasing F (q.box j B b F) x) : q.Coupon j B b x :=
  ⟨_, _, lease, D.boxPays z hb (Lease.light lease) (.of_forall fun _ => le_rfl),
    payZero (.of_forall fun _ => gap_self _)⟩

lemma Bid.get_coupon (D : q.Bid j B) (z : q.Setup) (hb : O.Valid b) :
    ∃ x, q.Coupon j B b x := by
  have hf : q.Single fun i => tUnit (M.N i) :=
    .of_forall fun i => (h i).c.unit_rank
  obtain ⟨x,l⟩ := z.issue hf (D.salBox hb _)
  exact ⟨x,D.coupon_box z hb l⟩

lemma Bid.raise (D : q.Bid j B) (z : q.Setup) (hb : O.Valid b) (coupon : q.Coupon j B b x)
    (le : b ≤ c) (hc : O.Valid c) :
    ∃ y, q.annual.Beats x y ∧ q.Coupon j B c y := by
  obtain ⟨F, U, l, _, tiny⟩ := coupon
  change q.Leasing F U x at l
  let V := fun i => q.box j B c F i ⊓ U i
  have hf := Lease.light l
  have sal : ∀ᶠ i in s.U.f, (h i).sal (V i) := by
    filter_upwards [Lease.sal l, D.salBox hc F] with i hu hv using (h i).shelf.inf hv hu
  obtain ⟨y,l'⟩ := z.issue hf sal
  refine ⟨y, z.beats l l' (.of_forall fun _ => inf_le_right), F, V, l',
    D.boxPays z hc hf (.of_forall fun _ => inf_le_left), ?_⟩
  apply tinyTriangle (D.anti_box z hb hc le hf) tiny
  refine .of_forall fun i => ⟨gap_nonneg .., le_trans ?_ (gap_triangle _ _ (U i))⟩
  change gap (q.box j B c F i) (_ ⊓ _) ≤ gap _ _
  simp only [gap, ← inf_assoc, inf_idem, le_refl]

end Calendar

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Palette.Dipping
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.Bidding

/-!
# Arbitrary fee shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}

namespace Period
variable {s : Station I} {h : Holders p} {O : Orchard σ} {q : Period s h O}
variable {A B C : I → Tokens} {x : Qty} {m : I → Marker}

abbrev price (q : Period s h O) (A : I → Tokens) (a : O.Fee) := (q.panel a).on A
abbrev shift (q : Period s h O) (w : ℝ) (i : I) := (h i).width * (w / q.W)

private lemma seatTop {g : Mirror.Gear} (X Y : g.N) :
    reseat (g := g) Y (⊤ : g.c.Cut X) = ⊤ := by
  unfold reseat
  split
  · subst Y; rfl
  · rfl

lemma price_zero (q : Period s h O) (A : I → Tokens) (i : I) : q.price A 0 i = ⊤ := by
  change reseat (g := h.gears i) (M.V i (A i))
    ((q.wallet i (A i).pay).sticker (holders h) 0 i) = _
  rw [Register.sticker_zero]
  exact seatTop ..


namespace Palette
variable (P : Palette q)
include P

open Budget

lemma shift_eq (g : PlainPage s A) (w : ℝ) :
    ∀ᶠ t in s.U.f, ∀ᶠ i in (q.year t).f,
      q.shift w i = ((q.till A t).acct i).stall.width * w := by
  filter_upwards [P.sizes g] with t r
  filter_upwards [r] with i hi
  rw [shift, ←hi.1, mul_assoc, mul_div_cancel₀ _ P.Wpos.ne']

variable {a b : O.Fee} {w : ℝ}

lemma kill (g : PlainPage s A) (ha : O.Valid a) (hb : O.Valid b)
    (hw : 0 ≤ w) (le : b ≤ addC a w) :
    (q.coin A).pays
      (fun i => gap ((tau (q.shift w i) _).push (q.price A a i)) (q.price A b i)) 0 := by
  have D := P.bid g
  apply D.tiny P.setup
  filter_upwards [D.readout ha, D.readout hb, P.shift_eq g w]
  rintro t ⟨e⟩ ⟨f⟩ wt
  apply payEq (e.fiscal.kill e.room.1 hw le e.full.pay f.full)
  filter_upwards [e.sync, f.sync, wt] with i s r u using ((s.push u).gap_eq r).symm

lemma low (g : PlainPage s A) (ha : O.Valid a) (hw : 0 ≤ w) :
    (q.coin A).pays
      (fun i => gap (q.price A (addC a w) i) ((tau (q.shift w i) _).push (q.price A a i))) 0 := by
  have D := P.bid g
  apply D.tiny P.setup
  filter_upwards [D.readout ha, D.readout (ha.shift P.loose.sound hw),
    P.shift_eq g w, P.deep g hw]
  rintro t ⟨e⟩ ⟨f⟩ wt deep
  apply payEq (e.fiscal.low (t := w) e.room.1 f.room deep e.full f.full.pay)
  filter_upwards [e.sync, f.sync, wt] with i s r u using (r.gap_eq (s.push u)).symm

lemma pull (g : PlainPage s A) (ha : O.Valid a) (hw : 0 ≤ w) :
    (q.coin A).pays
      (fun i => gap ((tau (q.shift w i) _).pull (q.price A (addC a w) i)) (q.price A a i)) 0 := by
  have D := P.bid g
  apply D.tiny P.setup
  filter_upwards [D.readout ha, D.readout (ha.shift P.loose.sound hw), P.shift_eq g w]
  rintro t ⟨e⟩ ⟨f⟩ wt
  apply payEq (e.fiscal.pull e.room.1 hw f.room e.full f.full.pay)
  filter_upwards [e.sync, f.sync, wt] with i s r u using ((r.pull u).gap_eq s).symm

lemma mirror (a : q.annual.Post 0 A m) : q.Mirrors A m := by
  intro b hb w hw
  have g := (post_steady a).toPlainPage
  have h' := hb.shift P.loose.sound hw
  have d := P.display a hb
  have e := P.display a h'
  have f := d.push (w / q.W)
  have u := P.pledged a
  exact ⟨u.bridge P.setup f e (P.kill g hb h' hw le_rfl),
    u.bridge P.setup e f (P.low g hb hw),
    u.bridge P.setup (e.pull (w / q.W)) d (P.pull g hb hw)⟩

lemma zero_live (a : Mark s x A m) : O.Live (q.z A) 0 :=
  P.loose.free.live (P.loose.extensive a.white (Station.variety_near a.width).1)

lemma start (a : q.annual.Post 0 A m) :
    q.annual.Goes A m ⊤ (q.annual.plate 0 0) := by
  apply (P.pledged a).bridge P.setup (Holders.shows_top P.setup.valid) (P.display a .zero)
  apply tendsto_const_nhds.congr'
  apply Eventually.of_forall
  intro i
  change 0 = gap ⊤ (q.price A 0 i) / _
  rw [price_zero]
  simp

lemma whole : q.annual.Whole where
  debit := P.loose.debit
  continuous := q.paint.continuous_on_pi
  awake := trivial
  extensive _ w := P.loose.free.live (P.loose.extensive w le_rfl)
  white v := P.zero_live v
  start := P.start
  low v a ha := by
    have d := P.setup.show_pushW (P.display v ha)
    apply (P.pledged v).bridge P.setup
      (P.display v (ha.shift P.loose.sound P.Wpos.le)) d
    simpa only [shift, div_self P.Wpos.ne', mul_one] using!
      P.low (post_steady v).toPlainPage ha P.Wpos.le
  even v _ ha _ hw := P.even v ha hw

end Palette
end Period

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian

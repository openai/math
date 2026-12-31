module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.DateCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.GearSync

/-!
# Year shelving via bids

Prices bid to era-wise full payers, with fiscal laws.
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

/-- A reading at one fee. -/
structure Quote (q : Calendar s h O H S T J) (k : H) (A : I → Tokens) (a : O.Fee) (t : T) where
  r : ℝ
  plate : Epic.Plate (q.gears t) ((q.books t).v (q.tag A t))
  fiscal : (q.reg A t).Fiscal r
  sync : q.Shows k A a t plate
  room : (q.reg A t).crate.Room (q.fee k a t)
  full : (q.reg A t).Full (q.fee k a t) plate

abbrev delta (q : Calendar s h O H S T J) (k : H) (A : I → Tokens) (a b : O.Fee) :=
  fun i => gap (q.price k A a i) (q.price k A b i)

lemma Quote.eq {t : T} (e : q.Quote k A a t) (f : q.Quote k A b t) :
    (fun i => gap (e.plate i) (f.plate i)) =ᶠ[(q.v t).f] q.read t (q.delta k A a b) := by
  filter_upwards [e.sync, f.sync] with _ a b using (a.gap_eq b).symm

namespace Bid

variable (D : q.Bid k A) (z : q.Setup)
include D

lemma readout (ha : O.Valid a) : ∀ᶠ t in q.u.f, Nonempty (q.Quote k A a t) := by
  filter_upwards [D.full _ ha, D.room _ ha, D.fiscal] with _ p rm f
  obtain ⟨_, e, h⟩ := p
  obtain ⟨_, fiscal⟩ := f
  exact ⟨⟨_, _, fiscal, e, rm.1, h⟩⟩


lemma mono (ha : O.Valid a) (hb : O.Valid b) (le : a ≤ b) :
    ∀ᶠ t in q.u.f, q.fee k a t ≤ q.fee k b t := by
  have face : FaceCover (fun _ : Fin 1 => b) a := fun i => ⟨0, le i⟩
  filter_upwards [D.cover one_pos _ _ (fun _ => hb) ha face] with t ht i
  obtain ⟨_, h⟩ := ht i
  exact h

lemma reads_delta (ha : O.Valid a) (hb : O.Valid b) (le : a ≤ b) :
    ∀ᶠ t in q.u.f, (q.purse A t).pays (q.read t (q.delta k A a b)) (q.gain k A a b t) := by
  filter_upwards [D.readout ha, D.readout hb, D.mono ha hb le]
  rintro t ⟨e⟩ ⟨f⟩ l
  exact payEq (e.fiscal.gap_limit e.full f.full e.room f.room l) (e.eq f)

include z

lemma anti (ha : O.Valid a) (hb : O.Valid b) (le : a ≤ b) :
    (q.coin A).pays (q.delta k A b a) 0 := by
  apply D.tiny z
  filter_upwards [D.readout ha, D.readout hb, D.mono ha hb le]
  rintro t ⟨e⟩ ⟨f⟩ l
  exact payEq (e.fiscal.spans e.full (f.full.pay.anti l)) (f.eq e)

lemma strip (ha : O.Live (q.z k A) a) (pay : q.Charged k A) {w} (hw : 0 < w) :
    (q.coin A).pays (q.delta k A a (addC a w)) (w * O.gross (q.z k A)) :=
  D.pays_limit z (pay _ ha _ hw)

    (D.reads_delta ha.valid (ha.valid.shift z.sound hw.le) (fun _ => le_add_of_nonneg_right hw.le))

lemma drip (ha : O.Valid a) (hb : O.Valid b) (le : a ≤ b) (rain : q.Dribble k A)
    {r} (leak : ∀ᶠ y in 𝓝 (q.z k A), O.leak y a b r) :
    (q.coin A).max r (q.delta k A a b) := by
  refine allMax fun x hx => D.max_annual z ?_
  filter_upwards [D.reads_delta ha hb le, rain a b r ha hb le leak _ (sub_pos.mpr hx)] with t f g
  rw [add_sub_cancel] at g
  exact raiseMax (toMax f) g

lemma face {n : ℕ} (hn : 0 < n) {a : Fin n → O.Fee}
    (ha : ∀ i, O.Valid (a i)) (hb : O.Valid b) (face : FaceCover a b) :
    (q.coin A).pays
      (fun i => gap (Finset.univ.inf fun j => q.price k A (a j) i) (q.price k A b i)) 0 := by
  have ro : ∀ᶠ t in q.u.f, ∀ j, Nonempty (q.Quote k A (a j) t) :=
    eventually_all.mpr fun j => D.readout (ha j)
  apply D.tiny z
  filter_upwards [ro, D.readout hb, D.cover hn _ _ ha hb face]
  rintro t es ⟨f⟩ cv
  let e := fun j => (es j).some
  apply payEq (f.fiscal.cover (fun j => (e j).full) f.full cv)
  have sync : ∀ᶠ i in (q.v t).f, ∀ j, Sync (q.gears t i).c.Cut
      (q.price k A (a j) (q.when_ t i)) ((e j).plate i) :=
    eventually_all.mpr fun j => (e j).sync
  filter_upwards [sync, f.sync] with i sa sb
  exact ((Sync.infs sb.src sa _).gap_eq sb).symm

lemma killW (ha : O.Valid a) :
    (q.coin A).pays
      (fun i => gap (pushW h (q.price k A a) i) (q.price k A (addC a q.W) i)) 0 := by
  apply D.tiny z
  filter_upwards [D.readout ha, D.readout (ha.shift z.sound z.window.le), D.width, D.shift _ ha]
  rintro t ⟨e⟩ ⟨f⟩ wt sh
  apply payEq (e.fiscal.kill e.room.1 z.window.le sh e.full.pay f.full)
  filter_upwards [e.sync, f.sync, wt] with i sa sb w using ((sa.push w.symm).gap_eq sb).symm

lemma stocked (P : q.Pledged A m) (pay : q.Charged k A) (rain : q.Dribble k A) :
    q.annual.Stocked k A m where
  shelf := by
    apply shelving
    · intro n hn a b ta tb cov
      have ha := fun i => (ta i).valid
      exact (P.pair z (Holders.shows_inf z.valid _ (fun j => D.display z (ha j)))
        (D.display z tb.valid)).pays (D.face z hn ha tb.valid cov)
    · intro a w ta tb weak hw
      exact (P.pair z (D.display z ta.valid) (D.display z tb.valid)).pays
        (D.strip z (ta.live weak) pay hw)
    · intro a b r ta tb le leak
      exact (P.pair z (D.display z ta.valid) (D.display z tb.valid)).max
        (D.drip z ta.valid tb.valid le rain leak)
  free a ha := by
    filter_upwards [z.sleeve, D.sal a ha] with i l hs using l.free hs
  kill a ha := P.bridge z (z.show_pushW (D.display z ha))
    (D.display z (ha.shift z.sound z.window.le)) (D.killW z ha)

end Bid
end Calendar

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian

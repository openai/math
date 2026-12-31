module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Whistle
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.Heat
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.Refill
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Tickets

/-!
# Listener earnings

A reader yields a star on a salable trim. The residual-loss hypothesis
implies negligible shortfall after augmenting the trim with any more
expensive buyer plate. Toll for this augmented trim has negligible
advantage over the reader: in the ticket calculation the extra
rectangle cost is negligible by multiplication of prices.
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

set_option backward.isDefEq.respectTransparency.types false in
/-- Reader trim certificate. -/
structure Listener (q : Calendar s h O H S T J) (j : H) (B : I → Tokens)
    (b : O.Fee) (x : Button M B) (F : Battery M) (V : h.Cuts (cell B F)) : Prop where
  single : q.Single F
  sal : ∀ᶠ i in s.U.f, (h i).sal (V i)
  le : ∀ᶠ i in s.U.f, V i ≤ q.box j B b F i
  star : ∀ᶠ i in s.U.f, (h i).g.Star (F i) (V i) (x i)
  step : (q.coin B).Light (q.box j B b F)
    (fun i => V i ⊔ pushW h (q.box j B b F) i)

namespace Listener

variable {F : Battery M} {V : h.Cuts (cell B F)} {x : Button M B}
  (l : q.Listener j B b x F V) (D : q.Market k A j B C)
include l

lemma dives : q.Dives F V x :=
  l.star.mono fun _ h => h.toDives

lemma carried (hb : O.Valid b) (D : q.Market k A j B C) : q.Carried k A j B C b x :=
  fun _ ha => D.carry ha hb l.single (D.buyer.boxPays D.base hb l.single l.le) l.dives

include D in
lemma fortune (ha : O.Valid a) (hb : O.Valid b) (t : q.Toll k A j B C a b) :
    q.Fortune k A j B C a b x := by
  intro w hw
  have hc := hb.shift D.base.sound hw.le
  let c := addC b w
  have eq : addC (a+b) w = a + c := funext fun i => add_assoc (a i) (b i) w
  have extra := D.right ha hc l.single
    (D.buyer.boxPays D.base hc l.single (.of_forall fun _ => le_rfl))
  rw [← eq] at extra
  let U := q.pad j B c V
  have sal : ∀ᶠ i in s.U.f, (h i).sal (U i) := by
    filter_upwards [l.sal, D.buyer.salBox hc F] with i v s using (h i).shelf.sup v s
  obtain ⟨y, lease⟩ := D.base.issue l.single sal
  have short : (q.coin B).pays (q.shortfall j B b F U) 0 :=
    D.buyer.refill D.base hb l.single l.step hw.le
  refine allMin fun r hr => ?_
  obtain ⟨δ, hd, high⟩ := t w hw _ (sub_pos.mpr hr)
  simp only [sub_sub_cancel] at high
  apply minTick (high F U y lease (raiseMax (toMax short) hd.le)) extra
  filter_upwards [l.star, lease] with i hx hy using
    Tickets.augment (g := h.gears i) _ _ _ hx hy.dives

lemma earns (z : q.Reliable) (d : q.Bid j B) (warm : q.Heats j B) (hb : O.Live (q.z j B) b) :
    q.annual.Earns x j b :=
  z.files d warm hb l.dives.rank (fun _ _ _ => l.carried hb.valid)
    (fun _ _ _ D _ ha => l.fortune D ha.valid hb.valid)

end Listener

lemma Reliable.listens (z : q.Reliable) : q.Listens := by
  intro j B b m P F t x goal paid D pledge warm hb ok tiny rd
  let V := fun i => (h i).c.map (t i) ⊤
  have f : h.Shows s.U (q.box j B b F) goal := (D.display z.toSetup hb.valid).wr F
  have g : h.Shows s.U V paid := by
    have k := (Holders.shows_top z.toSetup.valid).map t
    simp only [Mor.push_top] at k
    exact k
  have hf : q.Single F := by
    filter_upwards [z.sleeve, ok] with _ l e using (l.valid.rank _).trans e.1
  refine Listener.earns (F := F) (V := V) ?_ z D warm hb
  refine ⟨hf, g.mono fun _ a => a.2.1,
    pledge.reflect z.toSetup g f (ok.mono fun _ => And.right), ?_,
    pledge.refill z.toSetup f g tiny⟩
  filter_upwards [z.sleeve, rd, hf] with i l hx he
  refine l.stock.checked ⟨_, t i, rfl, ?_⟩ he
  change (h i).c.Reads (F i) (t i) (x i)
  unfold Palet.Reads
  rw [funext l.valid.rank]
  exact hx

end Calendar

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian

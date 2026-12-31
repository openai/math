module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Marking
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Payment
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit

/-!
# Plate comparison through markings

On ordinary test words, badge width exceeds nominal width
strictly, due to the markers. Thus live fees remain live.
Therefore marked plates coincide with canonical plates up to
negligible gap.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply
open scoped Ac
open Pillar (Orchard Annual Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}
  {s : Station I} {h : Holders p} {O : Orchard σ}
  {q : Period s h O}

variable {x : Qty} {a : O.Fee} {m : I → Marker} {A : I → Tokens}

lemma surplus [PrintingKit] (g : q.Good) (o : OrdMark s x A m) :
    ∀ᶠ i in s.U.f, s.F.White ((A i).pay.width - x) := by
  filter_upwards [o.width.le, o.plain, o.marked,
    (PrintingKit.claims g.printing).page (PrintingKit.ord o)]
    with i le p marked paid
  refine ⟨fun c hc => ?_, sub_nonneg.mpr (le.trans p.lower), ?_⟩
  · rw [Pi.sub_apply, o.white.supports c hc, sub_zero]
    exact Finset.sum_eq_zero fun b hb => ite_eq_right fun e =>
      hc (paid.1.face (Finset.mem_image.mpr ⟨b, hb, e⟩))
  intro j hj
  rw [← marked.2] at hj
  let t := (m i).token j
  have mem : t ∈ A i := marked.1.subset (Finset.mem_image.mpr ⟨_, hj, rfl⟩)
  refine ⟨t.pay.col.2, ?_⟩
  change 0 < (A i).pay.width t.pay.col - _
  refine sub_pos.mpr ((le t.pay.col).trans_lt ?_)
  rw [Tokens.pay_width]
  refine Finset.sum_lt_sum (fun t ht => (show t.Dry from p t ht).lower _) ⟨_, mem, ?_⟩

  have z : t.width t.pay.col = 0 := by
    unfold Token.width
    split <;> rfl
  rw [z, Badge.width, ite_eq_left rfl]
  exact t.pay.pos

lemma Good.live_page [PrintingKit] (g : q.Good) (o : OrdMark s x A m)
    (l : O.Live (q.annual.ink x) a) :
    ∀ᶠ i in s.U.f, O.Live (q.pigment (A i).pay) a := by
  change O.Live (q.paint (s.here x)) _ at l
  filter_upwards [surplus g o] with i w
  have b := g.free.live (g.extensive w le_rfl)
  have c := b.add l g.sound
  rwa [← map_add, ← map_add, sub_add_cancel, zero_add] at c

abbrev Piece (h : Holders p) (A : I → Tokens) := h.Cuts (fun i => M.V i (A i))

def Inked (q : Period s h O) (a : O.Fee) (P : Piece h A) : Prop :=
  ∀ᶠ t in s.U.f, let α := (A t).pay
    ∃ E, (q.wallet t α).Full a E ∧
      ∀ᶠ i in (q.year t).f, Sync (h i).c.Cut (P i) (E i)

variable [PrintingKit]

lemma Good.inked (g : q.Good) (o : OrdMark s x A m) (v : O.Valid a) :
    q.Inked a ((q.panel a).on A) := by
  filter_upwards [(PrintingKit.claims g.printing).page (PrintingKit.ord o), g.ae_room v,
    g.imprint.alignment, q.D.epoch.fixed] with t p r b f
  refine ⟨_, Register.Printable.full (b _ p.1).2.1 (r _ p.1), ?_⟩
  exact q.booklet.pin_sync p.2 f (.of_forall fun _ => rfl)

lemma Good.inked_mark (g : q.Good) (o : OrdMark s x A m) (l : O.Live (q.annual.ink x) a)
    {z : Marking h.gears} (f : q.Follows z a) {P : Piece h A}
    (p : ∀ᶠ i in s.U.f, z 1 i (A i).pay _ (P i)) :
    q.Inked a P := by
  filter_upwards [(PrintingKit.claims g.printing).page (PrintingKit.ord o), g.live_page o l,
    f, q.D.epoch.eventually_iff.mp p] with t j l f p
  let α := (A t).pay
  specialize f α j.1 1 zero_lt_one
  rw [Nat.cast_one, inv_one, one_smul] at f

  let E (i) := reseat (g := h.gears i) ((q.b i).v α) (P i)
  have s : ∀ᶠ i in (q.year t).f, Sync (h i).c.Cut (P i) (E i) :=
    j.2.page.mono fun i e => (reseat_sync (g := h.gears i) e _).symm
  refine ⟨E, f l E ?_, s⟩
  filter_upwards [s, p, j.2.paid] with i s p paid
  rw [paid] at p
  exact (s.map (fun _ => Prop) (z 1 i α) (Q := fun _ : Type => Prop)).eq ▸ p

omit [PrintingKit] in
lemma syncGap {g : Mirror.Gear} {X Y : g.N}
    {a b : g.c.Cut X} {a' b' : g.c.Cut Y}
    (s : Sync g.c.Cut a a') (t : Sync g.c.Cut b b') :
    gap a b = gap a' b' := by
  cases s
  rw [t.eq]

set_option backward.isDefEq.respectTransparency.types false in
lemma Good.compare (g : q.Good) (o : OrdMark s x A m) (v : O.Valid a)
    {P Q : Piece h A} (p : q.Inked a P) (q' : q.Inked a Q) :
    (h.cash s m).Light P Q := by
  have w := PrintingKit.claims g.printing
  apply q.D.epoch.tendsto
  filter_upwards [w.page (PrintingKit.ord o), g.ae_room v, g.imprint.alignment, p, q',
    q.D.epoch.eventually_iff.mp (w.rate o)] with t j r b p q' k
  obtain ⟨⟨_, fi⟩, _, unit⟩ := b _ j.1
  obtain ⟨E, f, s⟩ := p
  obtain ⟨F, f', s'⟩ := q'
  have r := r _ j.1
  have lim := fi.gap_limit f f' r r le_rfl
  rw [sub_self] at lim
  unfold Pillar.Cash.pays at lim
  have d := lim.div_const q.W
  rw [zero_div] at d
  refine d.congr' ?_
  filter_upwards [j.2.paid, unit, k, s, s'] with i paid u k s s'
  rw [paid] at k
  let l := (q.booklet.page (A t).pay i).stall
  change _ / (l.width * l.unit) / _ = gap (P i) (Q i) / ((h i).width * _)
  rw [div_div, syncGap (g := h.gears i) s s', ← u.1, ← k, ← u.2, mul_right_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

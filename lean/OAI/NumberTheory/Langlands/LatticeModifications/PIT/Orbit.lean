module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LibrationRise
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.PowerRetract
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Libration: unmarked seed changes

Any two grown seeds of the **same nominal width** admit a vacuum zigzag
through such seeds, not changing batteries except a direct transition.
In particular if limiting ranks agree, we can apply glide-iso and plate
coverage theorems at every step, also after tensoring an auxiliary.

Path: first take a fresh occurrence. Two disjoint occurrences connect
via the union filled also with a fresh negative occurrence. Both increments
are nonnegative annually since yearly widths approach nominal from above.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT
open Supply
open scoped Ac

variable {I : Type} {M : Machine I} {U : UFrame I} {r : Region M}

namespace Shoot

private theorem rises_of {x y : Grain M.N}
    (w : ∀ᶠ i in U.f, x.year i ≤ y.year i)
    (h : ∀ᶠ i in U.f, ∃ f : Libration.Spark M i (x.w i) (y.w i) (x.aux i) (y.aux i),
      Libration.Risen M i (r i) f) :
    ∃ f : Shoot M x y, f.Rises U r := by
  exact ⟨fun i => Classical.epsilon (Libration.Risen M i (r i)),
    w, h.mono fun _ hi => Classical.epsilon_spec hi⟩

theorem rises_wire (b : BankZone U r) (a : Aglet I) (X Y) :
    ∃ f : Shoot M (a.bed X) (a.bed Y), f.Rises U r := by
  refine rises_of (Eventually.of_forall (fun _ => le_refl _)) ?_
  filter_upwards [b] with i b
  rcases le_total ((M.bench i).rank (X i)) ((M.bench i).rank (Y i)) with h | h
  · obtain ⟨p, q, e, s, _⟩ := (M.bench i).box_retract b h
    exact ⟨_, .wire _ p s q (.inl e)⟩
  · obtain ⟨p, q, e, _, s⟩ := (M.bench i).box_retract b h
    exact ⟨_, .wire _ q s p (.inr e)⟩

theorem rises_gain {a z : Aglet I} (money : Wealth M) (b : BankZone U r)
    (d : Aglet.Free U a z) (w : ∀ᶠ i in U.f, 0 ≤ (z.w i).width) (X) :
    ∃ f : Shoot M (a.bed X) ((a + z).bed X), f.Rises U r := by
  apply rises_of
  · filter_upwards [d, w] with i d w
    change _ ≤ Tokens.width (a.w i ∪ z.w i)
    rw [Tokens.width_union d]
    exact le_add_of_nonneg_right w
  filter_upwards [b, d] with i b d
  obtain ⟨g, v, s⟩ := mint_bank (money i) b (z.w i)
  have e : deg (z.w i) = deg (a.w i ∪ z.w i) - deg (a.w i) :=
    by rw [deg_union d, add_sub_cancel_left]
  exact ⟨_, .seed g v s _ e⟩

end Shoot

namespace Hedge
variable {H : Hedge M} {x : Qty}

private abbrev Lit (H : Hedge M) (x : Qty) (a : Aglet I) : Prop :=
  H.Ready a ∧ a.width = x

private theorem refill
    (stock : WellStocked H.st.U H.st.K H.st.F) (role : HasRole H.st.U H.roles)
    {A} (h : H.Using A) (pos : H.st.F.supports x) :
    ∃ a, Lit H x a ∧ ∀ᶠ i in H.st.U.f, Disjoint (A i) (a.w i) := by
  obtain ⟨_, l⟩ := stock.has_heading
  obtain ⟨Y, rY, per⟩ := l.leading.refill role h.spare.batchSpare h.valid (.const l.1 pos)
  refine ⟨⟨Y, x⟩, ⟨⟨rY, (Approaches.const pos).congr ?_⟩, rfl⟩, ?_⟩
  all_goals filter_upwards [per] with i t
  · exact t.2.2.symm
  · exact t.1.disjoint

variable (stock : WellStocked H.st.U H.st.K H.st.F) (role : HasRole H.st.U H.roles)
  (money : Wealth M) (bank : BankZone H.st.U r)
  (X : ∀ i, M.N i) {a b : Aglet I}

include money bank in
private theorem leg {c} (ha : Lit H x a) (hc : Lit H 0 c) (d : Aglet.Free H.st.U a c) :
    Libration H.st.U r (fun a => a.bed X) (Lit H x) a (a + c) := by
  obtain ⟨_, e⟩ := Shoot.rises_gain money bank d ((hc.1.width.le).mono fun _ h => hc.2 ▸ h) X
  refine .step ha ?_ _ e
  exact ⟨⟨ha.1.usage.union hc.1.usage, ha.1.width.union hc.1.width d⟩,
    by rw [Aglet.add_width, ha.2, hc.2, add_zero]⟩

private theorem merge {c} (hb : Lit H x b) (hc : Lit H (-x) c) (d : Aglet.Free H.st.U b c) :
    Lit H 0 (b + c) :=
  ⟨⟨hb.1.usage.union hc.1.usage, hb.1.width.union hc.1.width d⟩,
    by rw [Aglet.add_width, hb.2, hc.2, add_neg_cancel]⟩

private theorem pair_refill (ha : Lit H x a) (hb : Lit H x b) {y}
    (s : WellStocked H.st.U H.st.K H.st.F) (rr : HasRole H.st.U H.roles)
    (hy : H.st.F.supports y) :
    ∃ c, Lit H y c ∧ Aglet.Free H.st.U a c ∧ Aglet.Free H.st.U b c := by
  obtain ⟨c, h, t⟩ := refill s rr (ha.1.usage.union hb.1.usage) hy
  exact ⟨c, h, eventually_and.mp (t.mono fun _ => Finset.disjoint_union_left.mp)⟩

include stock role money bank

private theorem cross_leg (ha : Lit H x a) (hb : Lit H x b) (d : Aglet.Free H.st.U a b) :
    Libration H.st.U r (fun a => a.bed X) (Lit H x) a b := by
  have p : H.st.F.supports x := ha.2 ▸ ha.1.width.supports
  obtain ⟨c, h, ea, eb⟩ := pair_refill ha hb stock role p.neg
  have one := leg money bank X ha (merge hb h eb)
    ((d.and ea).mono fun _ => Finset.disjoint_union_right.mpr)
  have two := leg money bank X hb (merge ha h ea)
    ((d.and eb).mono fun _ q => Finset.disjoint_union_right.mpr ⟨q.1.symm, q.2⟩)
  rw [add_left_comm] at two
  exact one.trans two.symm

theorem librateAglet (ha : H.Ready a) (hb : H.Ready b) (ea : a.width = x) (eb : b.width = x) :
    Libration H.st.U r (fun a => a.bed X) (fun a => H.Ready a ∧ a.width = x) a b := by
  have p : H.st.F.supports x := ea ▸ ha.width.supports
  obtain ⟨_, h, da, db⟩ := pair_refill ⟨ha, ea⟩ ⟨hb, eb⟩ stock role p
  exact (cross_leg stock role money bank X ⟨ha, ea⟩ h da).trans
    (cross_leg stock role money bank X ⟨hb, eb⟩ h db).symm

variable {s t : Grain M.N}

theorem librateWhere (P : (∀ i, M.N i) → Prop)
    (hs : H.Grown s) (ht : H.Grown t) (es : s.width = x) (et : t.width = x)
    (ps : P s.aux) (pt : P t.aux) :
    Libration H.st.U r id (fun s => H.Grown s ∧ s.width = x ∧ P s.aux) s t := by
  have k := librateAglet (a := s.ag) (b := t.ag) stock role money bank s.aux
    ⟨hs.usage, hs.width⟩ ⟨ht.usage, ht.width⟩ es et
  obtain ⟨f, h⟩ := Shoot.rises_wire bank t.ag s.aux t.aux
  refine .trans (y := t.ag.bed s.aux) ?_ ?_
  · exact k.map (fun a => a.bed s.aux) (fun _ u =>
     ⟨⟨u.1.usage, u.1.width, hs.bound⟩, u.2, ps⟩) (fun _ => rfl)
  · exact .step ⟨⟨ht.usage, ht.width, hs.bound⟩, et, ps⟩ ⟨ht, et, pt⟩ f h

/-- Libration keeping an exact battery. -/
theorem librateAt :
    let N := fun s => H.Grown s ∧ s.width = x ∧ s.aux = X
    N s → N t → Libration H.st.U r id N s t :=
  fun hs ht => librateWhere stock role money bank (· = X) hs.1 ht.1 hs.2.1 ht.2.1 hs.2.2 ht.2.2

/-- Libration keeping a limiting rank. -/
theorem librate {c : ℝ} :
    let N := fun s => H.Grown s ∧ s.width = x ∧ rank M H.st.U s.box = c
    N s → N t → Libration H.st.U r id N s t :=
  fun hs ht => librateWhere stock role money bank
    (fun Y => rank M H.st.U (Grain.byWire Y).box = c)
    hs.1 ht.1 hs.2.1 ht.2.1 hs.2.2 ht.2.2

end Hedge
end PIT

end OAI.NumberTheory.Langlands.LatticeModifications

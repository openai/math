module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dance
public import OAI.NumberTheory.Langlands.Serre.AbelDefs

import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Node
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.ReelPay
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Signed calls by passive insertion

Assuming availability of paying additions, `Kindled` implies
`Flammable`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Supply PIT Peak Filter
open scoped Ac ENNReal Topology

variable {I : Type} {M : Machine I}
variable {s : Station I} {S T : Finset ℕ}
variable {x y z : Qty} {m : I → Marker} {A D W : I → Tokens}

lemma augment (aw : Node s x A m)
    (wd : ∀ᶠ i in s.U.f, (W i).width = 0)
    (h : ∀ᶠ i in s.U.f, CatWords (A i) (W i) (D i)) :
    Augments s.U m W A D := by
  refine ⟨⟨h.mono fun _ e => e.left, ?_, aw.marked.mono fun _ e => e.1.subset⟩, h⟩
  filter_upwards [h, wd] with i e w
  rw [← e.eq, Tokens.width_union e.disj, w, add_zero]

variable {q : Call I}

private abbrev output (A E : I → Tokens) : I → Tokens := fun i => A i ∪ E i

lemma chamber (b : Bisects s S T) (p : q.Valid s S T x y)
    (aw : Node (s.onSlots S) z A (Slots.markers q.m S))
    (d : ∀ᶠ i in s.U.f, Disjoint (A i) (q.delta S i)) :
    ∀ᶠ i in s.U.f, CatWords (A i) (q.extra S T i) (output A (q.extra S T) i) :=
  (p.fresh b aw d).mono fun _ e => ⟨e, rfl⟩

lemma pare_extra (b : Bisects s S T) (p : q.Valid s S T x y) :
    ∃ u W : I → Tokens,
      let q₀ := { q with sat := u }
      q₀.AmberCall s S T x y ∧ (∀ᶠ i in s.U.f, (W i).width = 0) ∧
      ∀ᶠ i in s.U.f, CatWords (q₀.extra S T i) (W i) (q.extra S T i) := by
  obtain ⟨u, pu, pq⟩ := p.pare
  refine ⟨u, fun i => q.sat i \ u i, pq, pu.mono (fun i e => ?_), ?_⟩
  · rw [Tokens.width_sdiff e.subset, e.width, sub_self]
  · have disj := p.delta_amber.disjoint p.full_node b.disjoint
    have lag := (p.finalMark.onSlots T).later _ p.satellite.usage.spare p.satellite.usage.valid
    filter_upwards [pu, disj, lag] with i pi di li
    exact ⟨Finset.disjoint_union_left.mpr ⟨di.mono_right
        (Finset.sdiff_subset.trans Finset.subset_union_right),
      Finset.disjoint_union_left.mpr
        ⟨li.disjoint.symm.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩⟩,
      by simp only [Call.extra, Call.full, Call.delta, mark, Finset.union_assoc,
        Finset.union_sdiff_of_subset pi.subset]⟩

variable {R : Turret} {mass : ℝ} {L : Lamps M} {t : R.T}
private abbrev fare (s : Station I) (T : Finset ℕ) (mass : ℝ) (q : Call I) :=
  fun i => mass * s.unit (Slots.markers q.m T) i

lemma backs (b : Bisects s S T) (hm : 0 < mass)
    (aw : Node s z A q.m) (j : s.Adjusted)
    {r : Reel M (R.M t) (q.extra S T)} (hr : r.Rated s.U (fare s T mass q)) :
    (tag s q.m).Backs r.E (tag s (Slots.markers q.m S)) := by
  refine ⟨rfl, 1 / mass, ?_⟩
  change ∀ᶠ i in s.U.f, s.unit q.m i * (M.bench i).rank (r.E i) =
    (1 / mass) * s.unit (Slots.markers q.m S) i
  have split : ∀ᶠ i in s.U.f, s.unit q.m i =
      s.unit (Slots.markers q.m S) i * s.unit (Slots.markers q.m T) i :=
    (aw.to_mark j.pad j.trim).unit_split b
  filter_upwards [split, hr.2] with i h e
  have : 0 < s.unit (Slots.markers q.m T) i := Scale.unit_pos ..
  rw [h, e, fare]
  field_simp

abbrev bill (s : Station I) (S T : Finset ℕ) (q : Call I)
    (P : Chromatic L R) (r : Reel M (R.M t) (q.extra S T)) (A : I → Tokens)
    (k : ∀ i, Slip M i) :=
  (tag s (Slots.markers q.m S)).score L
    (r.movie A (signed P t (output A (q.extra S T)) k))

variable {B : Kite.Provider M} {P : Chromatic L R}

lemma joined_rate {V W : I → Tokens} {rate : I → ℝ} {J : Type}
    {r : Reel M J V} {U : UFrame I} {d : Addition M W}
    (hr : r.Rated U rate) (hd : d.Normal U) :
    (r.join d D).Rated U rate := by
  constructor
  · filter_upwards [hr.1, hd.1] with _ a b
    simp only [Bench.rank_tensor, a, b, mul_one]
  · filter_upwards [hr.2, hd.2] with _ a b
    simp only [Bench.rank_tensor, a, b, mul_one]

variable [Serre.Available.{0}]

theorem bill_move (th : Theatre L)
    (hm : 0 < mass) (b : Bisects s S T)
    (src : ∃ C, Anchor (s.onSlots S) L C)
    (j : Anchor s L B)
    (fee : ∀ i c, Protected s B (z+x+y) (P t i c))
    (p : q.Valid s S T x y)
    {r : Reel M (R.M t) (q.extra S T)} (hr : r.Rated s.U (fare s T mass q))
    (ad : Part s.U (Slots.markers q.m S) A D)
    (dw : Node (s.onSlots S) z D (Slots.markers q.m S))
    (dis : ∀ᶠ i in s.U.f, Disjoint (D i) (q.delta S i))
    {k l : ∀ i, Slip M i}
    (ka : Auth s (output A (q.extra S T)) k) (ld : Auth s (output D (q.extra S T)) l) :
    bill s S T q P r A k = bill s S T q P r D l := by
  let W := fun i => D i \ A i
  have aw := ad.node (s := s.onSlots S) dw
  have da : ∀ᶠ i in s.U.f, Disjoint (A i) (q.delta S i) :=
    (ad.subset.and dis).mono fun _ e => e.2.mono_left e.1
  have wd : ∀ᶠ i in s.U.f, (W i).width = 0 :=
    (ad.subset.and ad.width).mono fun _ e => by rw [Tokens.width_sdiff e.1, e.2, sub_self]
  have f := chamber b p aw da
  have g := chamber b p dw dis
  have v := p.target b dw dis
  have cat : ∀ᶠ i in s.U.f, CatWords (A i) (W i) (D i) :=
    ad.subset.mono fun _ e => ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset e⟩
  have out : ∀ᶠ i in s.U.f, CatWords (output A (q.extra S T) i) (W i)
      (output D (q.extra S T) i) := by
    filter_upwards [g, cat] with i gi ci
    exact ⟨Finset.disjoint_union_left.mpr ⟨ci.disj, gi.disj.symm.mono_right ci.right⟩,
      by rw [output, output, Finset.union_right_comm, ci.eq]⟩
  obtain ⟨d, hd⟩ := th W
  obtain ⟨C, c⟩ := src
  exact r.move d (fun _ => (j.full _).toGood)
    (f.and (out.and (cat.and g))) (hd _ _ j).1 hr.1 (backs b hm v j.toAdjusted hr)
    ((hd _ _ c).2 _ _ _ _ ⟨ad, cat⟩ dw).1
    (((hd _ _ j).2 _ _ _ _ (augment (p.target b aw da) wd out) v).2
      _ P t k l fee ka ld)

theorem bill_merge {u : I → Tokens} {d : Addition M W} (hd : Dances L d)
    (hm : 0 < mass) (b : Bisects s S T)
    (j : Anchor s L B)
    (fee : ∀ i c, Protected s B (z+x+y) (P t i c))
    (p : q.Valid s S T x y)
    (p₀ : Call.AmberCall {q with sat := u} s S T x y)
    (wd : ∀ᶠ i in s.U.f, (W i).width = 0)
    (cat : ∀ᶠ i in s.U.f, CatWords (Call.extra {q with sat := u} S T i)
      (W i) (q.extra S T i))
    {r : Reel M (R.M t) (Call.extra {q with sat := u} S T)}
    (hr : r.Rated s.U (fare s T mass q))
    (aw : Amber (s.onSlots S) z A (Slots.markers q.m S))
    (dis : ∀ᶠ i in s.U.f, Disjoint (A i) (q.delta S i))
    {k : ∀ i, Slip M i} (ka : Auth s (output A (q.extra S T)) k) :
    (tag s (Slots.markers q.m S)).score L
      (r.movie A (raw P t (output A (Call.extra {q with sat := u} S T)))) =
      bill s S T q P (r.join d _) A k := by
  let q₀ := { q with sat := u }
  have v := p₀.target_amber b aw dis
  have f := chamber b p₀.toValid aw.toNode dis
  have g := chamber b p aw.toNode dis
  have out : ∀ᶠ i in s.U.f, CatWords (output A (q₀.extra S T) i) (W i)
      (output A (q.extra S T) i) := by
    filter_upwards [g, cat] with _ gi ci
    exact ⟨Finset.disjoint_union_left.mpr ⟨gi.disj.mono_right ci.right, ci.disj⟩,
      by rw [output, output, Finset.union_assoc, ci.eq]⟩
  obtain ⟨l, al, e⟩ := amber_signed (s := s) P t
    (output A (Call.extra {q with sat := u} S T)) v.plain
  rw [← e]
  exact r.merge d (fun _ => (j.full _).toGood)
    (f.and (out.and (cat.and g))) (hd _ _ j).1
    (backs b hm v.toNode j.toAdjusted hr)
    (((hd _ _ j).2 _ _ _ _ (augment v.toNode wd out)
      (p.target b aw.toNode dis)).2 _ P t l k fee al ka)

/-- Positive pulses suffice. -/
public theorem Guard.flammable {H : Qty}
    (g : Guard s S T H P x y mass B) (th : Theatre L)
    (h : Kindled s S T H P x y mass) :
    Flammable s S T H P x y mass := by
  intro q p
  obtain ⟨u, W, p₀, wd, cat⟩ := pare_extra g.splits p
  obtain ⟨r₀, hr₀, win⟩ := h _ p₀
  obtain ⟨d, hd⟩ := th W
  let r : Stream M R (q.extra S T) := fun t => (r₀ t).join d _
  have hr : AtSpeed s S T mass q r := hr₀.mono fun _ e =>
    joined_rate e (hd _ _ g.joint).1
  refine ⟨r.flare, r.scaled hr, ?_⟩
  intro b hb A a
  obtain ⟨C, c⟩ := g.source
  obtain ⟨D, dw, dis, ad⟩ := superword c.stock (p.finalMark.onSlots S)
    (g.white b hb) a p.delta_payload.usage (.of_forall fun _ => Finset.subset_union_left)
  obtain ⟨A₀, a₀d, aw⟩ := dw.pare
  have da : ∀ᶠ i in s.U.f, Disjoint (A₀ i) (q.delta S i) :=
    (a₀d.subset.and dis).mono fun _ e => e.2.mono_left e.1
  obtain ⟨kd, hd'⟩ := (p.target g.splits dw dis).auth g.joint
  obtain ⟨k₀, h₀⟩ := (p.target g.splits aw.toNode da).auth g.joint
  refine r.visible (s := s) (win b hb A₀ aw da) ?_
  filter_upwards [ad, hr₀, hr, g.target b hb] with t at' ht₀ ht fee
  intro a Z k ka
  exact (bill_move th g.pos g.splits g.source g.joint fee p ht at' dw dis ka hd').trans
    (((bill_merge hd g.pos g.splits g.joint fee p p₀ wd cat ht₀ aw da h₀).trans
      (bill_move th g.pos g.splits g.source g.joint fee p ht a₀d dw dis h₀ hd')).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris

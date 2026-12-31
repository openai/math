module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Post
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Lanes

/-!
# Matching RAM tests through billing
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


variable {A B C : Ac} [Abel A] [Abel B] [Abel C] {X X' : A} {Y Y' : B} {Z Z' : C}
variable (x : Post X X') (y : Post Y Y') (z : Post Z Z')
  (R : RAM (Sb X)ᵒᵈ (Sb Y)ᵒᵈ (Sb Z)ᵒᵈ)
  (S : RAM (Sb X')ᵒᵈ (Sb Y')ᵒᵈ (Sb Z')ᵒᵈ)

private lemma trim {a l : Sb X} {b m : Sb Y} {c : Sb Z}
    (hb : m ≤ b) (hl : R.rel a m c) (hr : R.rel l b c)
    {p : Sb X} {q : Sb Y} {r : Sb Z}
    (hp : l ≤ p) (hq : m ≤ q) (hz : r ≤ c)
    (h : R.rel p q r) :
    R.rel (p ⊓ a : Sb X) (q ⊓ b : Sb Y) r :=
  R.sup_left (R.sup_right h (loosen R hr hp le_rfl hz))
    (loosen R hl le_rfl (le_inf hq hb) hz)

namespace Post

def zero (u) := x.cash.pull ⊥ ⊓ u
lemma zero_le_pull (u p) : x.zero u ≤ x.cash.pull p :=
  inf_le_left.trans (x.cash.pull_mono bot_le)

/-- Readback from a wider range. -/
def copy (u p) := x.cash.push (x.bill.pull (x.send p) ⊓ u)

lemma copy_large {u p} (hu : x.Shield u) (hp : p ≤ x.range) : p ≤ x.copy u p :=
  (x.read_send hp).ge.trans (x.cash.push_mono (inf_le_inf le_rfl hu.1))

lemma copy_inf {u a p} (hu : x.Shield u) (ha : a ≤ x.range) (hp : p ≤ a) :
    x.copy u p ⊓ a = p :=
  le_antisymm (x.reflect (inf_le_right.trans ha) (hp.trans ha)
    ((x.covers hu inf_le_right inf_le_left).trans
      (sup_le (Mor.push_le_iff.mpr inf_le_left) (x.floor_le _))))
    (le_inf (x.copy_large hu (hp.trans ha)) hp)

structure Express (u : Sb X) (v : Sb Y) : Prop where
  cash : R.Compat R x.cash.pull y.cash.pull z.cash.push
  bill : S.Compat R x.bill.pull y.bill.pull z.bill.push
  floor : S.rel x.floor y.floor z.floor
  wx : x.Shield u
  wy : y.Shield v
  left : R.rel u (y.zero v) z.thin
  right : R.rel (x.zero u) v z.thin

namespace Express
variable {x y z R S} {u : Sb X} {v : Sb Y}
  (h : Express x y z R S u v)
  {p : Sb X} {q : Sb Y} {r : Sb Z}

include h

lemma push (hp : p ≤ x.range) (hq : q ≤ y.range) (hr : r ≤ z.range)
    (hh : R.rel p q r) : S.rel (x.send p) (y.send q) (z.send r) := by
  rw [← z.pays hr] at hh
  have ht := trim R inf_le_right h.left h.right
    (x.zero_le_pull ..) (y.zero_le_pull ..) (z.raises _) ((h.cash ..).mpr hh)
  refine S.inf ((h.bill ..).mp (loosen R ht ?_ ?_ le_rfl))
    (loosen S h.floor (x.floor_le _) (y.floor_le _) le_rfl)
  · exact Mor.push_le_iff.mp (x.pays_wide h.wx inf_le_right hp (Mor.push_le_iff.mpr inf_le_left))
  · exact Mor.push_le_iff.mp (y.pays_wide h.wy inf_le_right hq (Mor.push_le_iff.mpr inf_le_left))

lemma copy_back (hr : r ≤ z.range)
    (hh : S.rel (x.send p) (y.send q) (z.send r)) :
    R.rel (x.copy u p) (y.copy v q) r := by
  rw [← z.pays hr]
  have ht := trim R inf_le_right h.left h.right
    (h.wx.2.trans (x.bill.pull_mono (x.floor_le p))) (h.wy.2.trans (y.bill.pull_mono (y.floor_le q)))
    (z.raises r) ((h.bill ..).mpr (loosen S hh le_rfl le_rfl le_sup_left))
  exact (h.cash ..).mp
    (loosen R ht (Mor.push_le_iff.mp le_rfl) (Mor.push_le_iff.mp le_rfl) le_rfl)

open Crystal
variable [EMeasured A] [EMeasured B] [EMeasured C]
  {ι : Type} [Fintype ι] {a : Screen ι X} {b : Screen ι Y} {c : Screen ι Z}
  (ha : a.hi ≤ x.range) (hb : b.hi ≤ y.range) (hc : c.hi ≤ z.range)
  (sp : a.Splits b c R)

include ha hb hc sp

lemma splits : (x.photo a ha).Splits (y.photo b hb) (z.photo c hc) S where
  total := sp.total
  support hp hq hr he :=
    h.push ((a.le_hi hp.compl).trans ha) ((b.le_hi hq.compl).trans hb) ((c.le_hi hr).trans hc)
      (sp.support hp hq hr he)

lemma back (hp : p ∈ Icc a.lo a.hi) (hq : q ∈ Icc b.lo b.hi) (hr : r ∈ Icc c.lo c.hi)
    (hh : S.rel (x.send p) (y.send q) (z.send r)) : R.rel p q r := by
  rw [← x.copy_inf h.wx ha hp.2, ← y.copy_inf h.wy hb hq.2]
  exact trim R b.lo_le_hi sp.left sp.right
    (hp.1.trans (x.copy_large h.wx (hp.2.trans ha))) (hq.1.trans (y.copy_large h.wy (hq.2.trans hb)))
    hr.2 (h.copy_back (hr.2.trans hc) hh)

lemma single {Q t} (si : a.Single b c R Q t) :
    (x.photo a ha).Single (y.photo b hb) (z.photo c hc) S Q t := by
  intro d e i j hi hj hl hd he _ _ _ hp' hq' hr' hh
  obtain ⟨p,hp,rfl⟩ := x.exists_read a.lo_le_hi ha hp'
  obtain ⟨q,hq,rfl⟩ := y.exists_read b.lo_le_hi hb hq'
  obtain ⟨r,hr,rfl⟩ := z.exists_read c.lo_le_hi hc hr'
  rw [x.cost _ _ hp.2 (packetMeas ..), y.cost _ _ hq.2 (packetMeas ..),
    z.cost _ _ hr.2 (packetMeas ..)]
  exact si d e i j hi hj hl hd he p q r hp hq hr (h.back ha hb hc sp hp hq hr hh)

end Express
end Post

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent

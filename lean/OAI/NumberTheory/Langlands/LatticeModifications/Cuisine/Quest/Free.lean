module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Margin test at bare Era apertures

A Booth may use any pair of slot widths witnessing `Free`.
Slots need not use every color, and this definition does not assume
even that the two faces are disjoint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Peak PIT Supply Lab Wall

namespace Quest

/-- Total width `z` is admissible for the raw kernel recipe whenever free at
the requisite mask apertures of each qualifying Duo. -/
def Leisure (F G : Face) (hx hy : Qty) (r : ℚ) (z : Qty) :=
  ∃ a b, z = a+b ∧ F.White (a - r • hx) ∧ G.White (b - r • hy)

theorem white_raise {F : Face} {a w : Qty}
    (ha : F.White a) (p : F.supports w) (h : a ≤ w) :
    F.White w where
  supports := p
  nonneg := ha.nonneg.trans h
  positive s hs := by
    obtain ⟨i,t⟩ := ha.positive s hs
    exact ⟨i,t.trans_le (h _)⟩

theorem white_shift {F : Face} {a u w : Qty}
    (ha : F.White (a-u)) (hw : 0 ≤ w) (p : F.supports w) :
    F.White (a+w-u) := by
  rw [add_sub_right_comm]
  exact white_raise ha (ha.supports.add p) (le_add_of_nonneg_right hw)

theorem white_walk {F : Face} {a u w : Qty}
    (ha : F.White (a-u)) (hw : F.White w) (n : ℕ) :
    F.White (a + n • w - u) :=
  white_shift ha (nsmul_nonneg hw.nonneg _) (by
    intro i hi; rw [Pi.smul_apply, hw.supports i hi, smul_zero])

lemma white_ne_zero {F : Face} {w : Qty} (h : F.White w)
    (hF : F.HasOneSlot) : w ≠ 0 := by
  rintro rfl
  obtain ⟨s,hs⟩ := hF
  obtain ⟨i,hi⟩ := h.positive s (by simp [hs])
  exact lt_irrefl (0 : ℚ) hi

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}

abbrev Free (p : Duo x y v) (h : ℚ) : Qty → Prop :=
  Leisure x.F y.F (x.F.extend x.H) (y.F.extend y.H) ((p.C+1)*h)

structure Single (x : Pod S B) : Prop where
  healthy : x.P.Healthy
  one : x.F.HasOneSlot

variable {p : Duo x y v}

lemma Single.live_iff (hx : Single x) (w : Qty) :
    x.P.ledger.live w 0 ↔ x.F.White w :=
  let v := hx.healthy.valid_ledger hx.one
  ⟨fun h => ⟨v.live_supports h, v.live_nonneg h, v.live_positive h⟩,
   fun h => hx.healthy.live_hor h.supports h.nonneg (white_ne_zero h hx.one)⟩

lemma Single.margin_iff (hx : Single x) (r) (e : Entry I x.P.Yaw) (he : e.yaw = 0) :
    Rees.Margin x r e ↔ x.F.White (e.width - r • x.F.extend x.H) := by
  unfold Rees.Margin
  rw [he]
  exact hx.live_iff _

lemma free_of_open {h : ℚ} (hx : Single x) (hy : Single y)
    (a : Rees.Bracket x y) (ha : Rees.Bracket.Open p h a)
    (hl : a.left.yaw = 0) (hr : a.right.yaw = 0) :
    Free p h (a.left.width + a.right.width) :=
  ⟨_, _, rfl,
    (hx.margin_iff _ _ hl).mp ha.left,
    (hy.margin_iff _ _ hr).mp ha.right⟩

end Quest

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

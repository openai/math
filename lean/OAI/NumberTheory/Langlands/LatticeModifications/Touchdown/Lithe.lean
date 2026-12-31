module

public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Primer
public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Budget

/-!
# The initial part fits the budget

Uniformly in used drawer. Cells are available up to design size. A cell's
*whole* inventory can blow the presentation budget; its initial part is
enough.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Touchdown

open Supply Filter

open Finset
open scoped Topology

private theorem fee_image {α : Type} (S : Finset α) (f : α → Token)
    (x : ℝ) (n : 0 ≤ x) (h : ∀ a, cost (f a) ≤ x) :
    fee (S.image f) ≤ S.card * x := by
  calc
    _ ≤ ∑ _ ∈ S.image f, x := by
      apply sum_le_sum
      intro _ a
      obtain ⟨_,_,rfl⟩ := mem_image.mp a
      exact h _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) n

private theorem biFee {α : Type} (S : Finset α) (f : α → Tokens) (x : ℝ)
    (h : ∀ a, fee (f a) ≤ x) :
    fee (S.biUnion f) ≤ S.card * x := by
  classical
  induction S using Finset.induction with
  | empty => simp [fee]
  | @insert a S e ih =>
    rw [biUnion_insert,card_insert_of_notMem e,Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    exact (fee_union ..).trans (add_le_add (h _) ih)

theorem fee_makeCell (l : Lane) (b j k : ℕ) :
    fee (l.makeCell b j k) ≤ 2 * l.shape.card * (k : ℝ) := by
  have sl : (l.shape.slots.card : ℝ) ≤ l.shape.card :=
    Nat.cast_le.mpr card_image_le
  unfold Lane.makeCell
  apply (fee_union ..).trans
  apply (add_le_add (fee_union ..) le_rfl).trans
  refine (add_le_add (add_le_add (biFee _ _ k ?_) (biFee _ _ k ?_))
    (biFee _ _ 0 ?_)).trans ?_
  · intro c
    apply (fee_image _ _ (mesh l.n) ?_ (fun _ => le_rfl)).trans
    · rw [card_range, Nat.cast_mul, mesh, Rat.cast_inv, Rat.cast_natCast, mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_one]
    · exact Rat.cast_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  · intro s
    simpa using fee_image (range k) (l.dust b j s) 1 zero_le_one (fun _ => le_rfl)
  · intro c
    exact (fee_union ..).trans ((add_le_add (fee_image _ _ 0 le_rfl fun _ => le_rfl)
      (fee_image _ _ 0 le_rfl fun _ => le_rfl)).trans (by simp))
  · rw [mul_zero,add_zero,two_mul,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right sl (Nat.cast_nonneg _))

variable {I : Type} {U : UFrame I} {l : I → Lane}

/-- Bounded number of colors on the lane. -/
def Lithe (U : UFrame I) (l : I → Lane) :=
  ∃ k, ∀ᶠ i in U.f, (l i).shape.card ≤ k

theorem lithe_of_shape {F} (h : ∀ᶠ i in U.f, (l i).shape = F) :
    Lithe U l :=
  ⟨F.card,h.mono fun _ e => le_of_eq (congrArg _ e)⟩

/-- Fits within one usable drawer's initial allotment. -/
def Saves (l : Lane) (A : Tokens) :=
  ∃ b ≤ l.n, ∃ j ≤ l.n, A ⊆ mini l b j

theorem budget_of_saves (h : Growing U l) (e : Lithe U l) {A}
    (s : ∀ᶠ i in U.f, Saves (l i) (A i)) :
    Budget U l A := by
  obtain ⟨k,ke⟩ := e
  constructor
  · filter_upwards [s] with i r
    obtain ⟨_,b,_,j,a⟩ := r
    exact a.trans (mini_sub.trans (Lane.cell_subset b j))
  · have t : Tendsto (fun i => ((l i).n : ℝ) / pot (l i)) U.f (𝓝 0) := by
      apply ((tendsto_natCast_atTop_atTop.comp h).const_div_atTop (1:ℝ)).congr'
      filter_upwards [h.eventually (eventually_gt_atTop 0)] with i p
      change 1 / ((l i).n : ℝ) = _
      rw [pot, sq, ← div_div, div_self (Nat.cast_ne_zero.mpr p.ne')]
    apply cheaper h (c := 2 * k * 4) (d := 2 * k * 4) t
    filter_upwards [s,ke] with i r le
    obtain ⟨b,_,j,_,a⟩ := r
    refine ⟨fee_nonneg _, (fee_mono a).trans ((fee_makeCell ..).trans ?_)⟩
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by positivity))
      (Nat.cast_nonneg _)).trans
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, ← mul_assoc,
      mul_add, mul_one]

theorem budget_mini {K : I → Kit} {F} {r} {b j}
    (h : Growing U l) (e : Lithe U l)
    (d : Drawer U K F l r b j) :
    Budget U l (fun i => mini (l i) (b i) (j i)) := by
  apply budget_of_saves h e
  filter_upwards [d.batch.le,d.role.le] with _ x y
  exact ⟨_,x,_,y,le_rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Touchdown

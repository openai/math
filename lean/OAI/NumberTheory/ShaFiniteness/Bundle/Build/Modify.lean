module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Compare
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Degrees
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Wire

/-!
# Two-cut rebate under lattice modification
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}


namespace Anchor.Wire

variable {W : WC wt} {R : Anchor W} [R.Law] {A B : W.Bundle}
variable {f : A.obj ⟶ₒ B.obj} {g : ∀ v, A.loc v ⟶ₜ B.loc v}
variable (h : R.Wire A B f g) (X : A.obj.Cut) (Y : B.obj.Cut)

include h in
def challenge (v) : Challenge (g v) where
  X := A.red v X
  Y := B.red v Y
  U := A.red v (X ⊓ f.comap Y)
  V := B.red v (f.map X ⊔ Y)
  left := A.red_mono v inf_le_left
  right := B.red_mono v le_sup_right
  stop := h.carries v ((f.gc ..).mpr inf_le_right)
  pass := h.carries v le_sup_left
  balance := by simp only [R.rank_red]; exact (f.len_grade X Y).symm

theorem defect_nonneg (v d) :
    0 ≤ A.defect B.face f (h.sends v) X Y d :=
  let a : Challenge.Endpt (g v) := ⟨_,_,h.sends v⟩
  (h.challenge X Y v).loss_nonneg a (a.down d)

private theorem combine {a b c d : WithBot ℝ} {x y u v z w : ℝ}
    (p : a + b + ↑w ≤ c + d)
    (q : x + y + z ≤ w + (u + v)) :
    (a + ↑x) + (b + ↑y) + ↑z ≤ (c + ↑u) + (d + ↑v) := by
  rw [add_add_add_comm a, add_add_add_comm c, add_assoc (a+b),
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add]
  refine (add_le_add (le_refl (a+b)) (WithBot.coe_le_coe.mpr q)).trans ?_
  rw [WithBot.coe_add, ← add_assoc]
  exact add_le_add p le_rfl

theorem rebate' (s : Finset V) (hA : A.changes ⊆ s) (hB : B.changes ⊆ s)
    (d : V → ℝ) :
    A.deg X + B.deg Y +
      ↑(∑ v ∈ s, wt v * A.defect B.face f (h.sends v) X Y (d v)) ≤
      A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) := by
  let a (v) : Challenge.Endpt (g v) := ⟨_,_,h.sends v⟩
  let b (v) : Challenge.Endpt (g v) := ⟨_,_,h.arrow.sends v⟩
  choose e he using fun v =>
    (h.challenge X Y v).compare (a v) (b v) (W.unit v) (d v)
  rw [A.deg_on hA, A.deg_on hA, B.deg_on hB, B.deg_on hB]
  refine combine (h.arrow.rebate X Y s e) ?_
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (W.pos v).le
  rw [← sub_le_iff_le_add, add_comm, add_sub_assoc, ← sub_sub]
  exact he v

theorem rebate (s : Finset V) (d : V → ℝ) :
    A.deg X + B.deg Y +
      ↑(∑ v ∈ s, wt v * A.defect B.face f (h.sends v) X Y (d v)) ≤
      A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) := by
  classical
  let t := (A.changes ∪ B.changes) ∪ s
  apply le_trans _ (h.rebate' X Y t
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left) d)
  refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun v _ _ => mul_nonneg (W.pos v).le (h.defect_nonneg ..))

end Anchor.Wire
end WC

end OAI.NumberTheory.ShaFiniteness

module

public import OAI.NumberTheory.Langlands.DegreeTensorDefs

/-!
# Strips in reverse degree systems
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

namespace Degree

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L] {D : Degree L}
  {x y a b : L}

def ExactAt (D : Degree L) (x y : L) : Prop :=
  D (x ⊔ y) + D (x ⊓ y) = D x + D y

theorem ExactAt.symm (h : D.ExactAt x y) : D.ExactAt y x := by
  unfold ExactAt
  rw [sup_comm, inf_comm, h, add_comm]

theorem ExactAt.shrink_left (h : D.ExactAt x y) (hx : D x ≠ ⊥)
    (ha : x ⊓ y ≤ a) (hax : a ≤ x) : D.ExactAt a y := by
  refine le_antisymm ?_ (D.supermod a y)
  have eq : a ⊓ y = x ⊓ y := (inf_le_inf_right _ hax).antisymm (le_inf ha inf_le_right)
  have sh := D.supermod (a ⊔ y) x
  rw [sup_comm _ x, ← sup_assoc, sup_eq_left.mpr hax, sup_inf_assoc_of_le _ hax,
    inf_comm y, sup_eq_left.mpr ha] at sh
  have cancel : AddLECancellable (D x) := by
    rw [← EReal.coe_toReal (D.ne_top x) hx]
    exact EReal.addLECancellable_coe _
  rw [eq, ← cancel.add_le_add_iff_right]
  calc
    _ = (D (a ⊔ y) + D x) + D (x ⊓ y) := by ac_rfl
    _ ≤ _ := add_le_add sh le_rfl
    _ = _ := by rw [add_comm _ (D a), add_assoc, h]; ac_rfl

theorem ExactAt.shrink (h : D.ExactAt x y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥)
    (ha : x ⊓ y ≤ a) (hax : a ≤ x)
    (hb : x ⊓ y ≤ b) (hby : b ≤ y) : D.ExactAt a b :=
  ((h.shrink_left hx ha hax).symm.shrink_left hy
    ((le_inf (inf_le_right.trans hax) inf_le_left).trans hb) hby).symm

end Degree

namespace IndepPair

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M]
  [CompleteLattice N] [Ranked N]
  {P : IndepPair L M N} {D : Degree L} {E : Degree M} {H : Degree N}
  {x x' : L} {y y' : M}

theorem strip_of_cylinders (h : H.ExactAt (P.left x) (P.right y))
    (hx : H (P.left x) ≠ ⊥) (hy : H (P.right y) ≠ ⊥) (hxx : x ≤ x') (hyy : y ≤ y') :
    H (P.rect x y' ⊔ P.rect x' y) + H (P.rect x y) =
      H (P.rect x y') + H (P.rect x' y) := by
  have v : H.ExactAt (P.rect x y') (P.rect x' y) :=
    h.shrink hx hy (P.rect_mono le_rfl hyy) inf_le_left
      (P.rect_mono hxx le_rfl) inf_le_right
  rwa [Degree.ExactAt, rect_inf_rect, inf_eq_left.mpr hxx, inf_eq_right.mpr hyy] at v

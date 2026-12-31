module

public import OAI.NumberTheory.Langlands.LatticeModifications.MulLaw
import OAI.CategoryTheory.Langlands.TensorInterchange

/-!
# Product orientation

Connect product on packet values with word book.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

theorem braid_tInterchange {C : Ac} [Tensor C] (A B D E : C) :
    (tBraid A B).hom ⊗ₐ (tBraid D E).hom ≫ₐ (tInterchange ..).hom =
    (tInterchange ..).hom ≫ₐ (tBraid ..).hom := by
  have h := tInterchange_braid A D B E
  replace h := congrArg (fun f => (tInterchange A D B E).inv ≫ₐ
    f ≫ₐ (tInterchange B E A D).inv) h
  rw [← tInterchange_inv, ← tInterchange_inv]
  simpa [Mor.seq_assoc] using h

namespace LatticeModifications.Graded

variable {N : Ac.{0}} {G : Type} [Tensor N] [AddCommGroup G]
variable (R : Graded N G) (x y : Atom N G)

def swing {a} (h : a = x.g) :
    Mor (R.v a ⊗ₒ x.aux) (x.val R) :=
  (tBraid _ _).hom ≫ₐ
    x.aux ◁ₐ ((congrArg R.v h).rec (aid _) : Mor (R.v a) (R.v x.g))

theorem swing_rfl :
    R.swing x rfl = (tBraid _ _).hom := by
  simp [swing]

theorem swing_iso {a} (h : a = x.g) : (R.swing x h).IsIso := by
  subst a
  rw [swing_rfl]
  exact (tBraid ..).hom_isIso

theorem swing_knot {a b c} (hx : a = x.g) (hy : b = y.g)
    (hz : c = (x.mul y).g) :
    R.swing x hx ⊗ₐ R.swing y hy ≫ₐ R.knot x y =
    (tInterchange ..).hom ≫ₐ
      R.mul (by subst a b c; rfl) ▷ₐ (x.aux ⊗ₒ y.aux) ≫ₐ
        R.swing (x.mul y) hz := by
  subst a b c
  rw [swing_rfl, swing_rfl, swing_rfl, knot, ← Mor.seq_assoc, braid_tInterchange,
    Mor.seq_assoc, ← tBraid_nat]

theorem knot_iso {a b c} (hx : a = x.g) (hy : b = y.g)
    (hz : a + b = c) (h : (R.mul hz).IsIso) : (R.knot x y).IsIso := by
  subst a b c
  exact R.knot_isIso x y h

end LatticeModifications.Graded
namespace LatticeModifications.PIT.Machine

variable {I : Type} (M : Machine I) (i : I)
variable (x y : Atom (M.N i) Grade)

theorem orient_eq (h : deg (word x) = x.g) :
    M.orient i x = (M.R i).swing x h := by
  unfold orient
  rw [dite_eq_left h]
  rfl

theorem orient_iso_clean (h : deg (word x) = x.g) :
    (M.orient i x).IsIso := by
  rw [M.orient_eq i x h]
  exact (M.R i).swing_iso x h

open Supply

theorem book_mul_cast (u v w : Tokens) (h : deg u + deg v = deg w) :
    (M.book i).mul u v w = (M.R i).mul h := by
  unfold book Graded.book
  dsimp
  rw [dite_eq_left h]

theorem orient_knot
    (hx : deg (word x) = x.g)
    (hy : deg (word y) = y.g)
    (hz : deg (word (x.mul y)) = (x.mul y).g) :
    M.orient i x ⊗ₐ M.orient i y ≫ₐ (M.R i).knot x y =
    (tInterchange ..).hom ≫ₐ
      (M.book i).mul (word x) (word y) (word (x.mul y)) ▷ₐ (x.aux ⊗ₒ y.aux) ≫ₐ
        M.orient i (x.mul y) := by
  rw [M.orient_eq i x hx, M.orient_eq i y hy, M.orient_eq i _ hz,
    M.book_mul_cast i _ _ _ (by rw [hx, hy, hz]; rfl)]
  exact (M.R i).swing_knot _ _ hx hy hz

theorem knot_iso_split
    (hx : deg (word x) = x.g) (hy : deg (word y) = y.g)
    (hd : Disjoint (word x) (word y))
    (h : ((M.book i).mul (word x) (word y) (word x ∪ word y)).IsIso) :
    ((M.R i).knot x y).IsIso := by
  rw [M.book_mul_cast i _ _ _ (deg_union hd).symm] at h
  exact (M.R i).knot_iso _ _ hx hy (deg_union hd).symm h


theorem book_braid_of_cat {u v w : Tokens} (h : CatWords u v w) :
    (M.book i).mul u v w = (tBraid _ _).hom ≫ₐ (M.book i).mul v u w := by
  rw [M.book_mul_cast i _ _ _ h.add, M.book_mul_cast i _ _ _ h.symm.add]
  exact (M.R i).braid ..

theorem swap_book_iso {u v : Tokens} (h : Disjoint u v)
    (e : ((M.book i).mul u v (u ∪ v)).IsIso) :
    ((M.book i).mul v u (v ∪ u)).IsIso := by
  rw [Finset.union_comm v u, M.book_braid_of_cat i (CatWords.symm ⟨h,rfl⟩)]
  exact (tBraid ..).hom_isIso.seq e

end LatticeModifications.PIT.Machine
end OAI.NumberTheory.Langlands

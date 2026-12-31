module

public import OAI.NumberTheory.Langlands.LatticeModifications.RibOps
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.Shank

/-! # Packet permutation operations: hom equations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PktPerm

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {p q r : Pkt N G}
variable (R : Graded N G) {F : AF N C} (A : Active F)

theorem hom_refl : (refl p).hom R A = Mat.id _ _ _ := by
  unfold hom Mat.id
  congr
  funext i
  simp [forth, Ent.id, refl]

theorem hom_trans (d : PktPerm p q) (e : PktPerm q r) :
    (d.trans e).hom R A = (d.hom R A).seq (e.hom R A) := by
  unfold hom
  rw [Mat.rows_seq_rows]
  congr
  funext i
  rw [forth, forth, forth, Ent.ofEq_seq, ← AF.map_seq]
  rfl

theorem hom_wl (d : PktPerm p q) (r) : (d.wl r).hom R A = (d.hom R A).wl r := by
  symm
  unfold hom
  apply Mat.eq_rows
  · rintro ⟨k,i⟩
    change ((Mat.rows _ (d.forth R A)).wl r).at _ (k,d.reindex i) = _
    rw [Mat.wl_same, Mat.rows_same, forth, Ent.wl_ofEq, A.wl_passive]
    simp [forth, wl]
    rfl
  · rintro ⟨k,i⟩ ⟨l,j⟩ e
    by_cases h : k = l
    · subst l
      have h : d.reindex i ≠ j := by rintro rfl; exact e rfl
      rw [Mat.wl_same, Mat.rows_ne _ _ h, Ent.wl_zero]
    · exact Mat.wl_ne _ _ _ _ h

theorem hom_wr (d : PktPerm p q) (r) : (d.wr r).hom R A = (d.hom R A).wr r := by
  symm
  unfold hom
  apply Mat.eq_rows
  · rintro ⟨i,k⟩
    change ((Mat.rows _ (d.forth R A)).wr r).at _ (d.reindex i,k) = _
    rw [Mat.wr_same, Mat.rows_same, forth, Ent.wr_ofEq, A.wr_passive]
    simp [forth, wr]
    rfl
  · rintro ⟨i,k⟩ ⟨j,l⟩ e
    by_cases h : k = l
    · subst l
      have h : d.reindex i ≠ j := by rintro rfl; exact e rfl
      rw [Mat.wr_same, Mat.rows_ne _ _ h, Ent.wr_zero]
    · exact Mat.wr_ne _ _ _ _ h

private theorem inv_at (d : PktPerm p q) (i j) (h : d.reindex i = j) :
    (d.inv R A).at j i =
      Ent.ofEq R A (by subst j; exact (d.degree _).symm) (F.map (d.isoAt i j h).inv) := by
  subst j
  exact Mat.cols_same d.reindex (d.back R A) _

theorem hom_symm (d : PktPerm p q) : d.symm.hom R A = d.inv R A := by
  symm
  apply Mat.eq_rows
  · intro j
    exact inv_at R A d _ j (d.reindex.apply_symm_apply j)
  · intro j i e
    exact Mat.cols_ne _ _ fun h => e (by
      change d.reindex.symm j = i
      rw [← h, Equiv.symm_apply_apply])

end OAI.NumberTheory.Langlands.LatticeModifications.PktPerm

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib

variable {I : Type} {M : Machine I} {p q r : Batch M.N}

theorem hom_refl : (refl p).hom = MX.id M p := by
  funext i j
  exact PktPerm.hom_refl ..

theorem hom_symm (d : Rib p q) : d.symm.hom = d.inv := by
  funext i j
  exact PktPerm.hom_symm _ _ (d.val i)

theorem hom_trans (d : Rib p q) (e : Rib q r) :
    (d.trans e).hom = d.hom.seq e.hom := by
  funext i j
  exact PktPerm.hom_trans _ _ (d.val i) (e.val i)

theorem hom_wl (d : Rib p q) (r) : (d.wl r).hom = d.hom.wl r := by
  funext i j
  exact PktPerm.hom_wl _ _ (d.val i) _

theorem hom_wr (d : Rib p q) (r) : (d.wr r).hom = d.hom.wr r := by
  funext i j
  exact PktPerm.hom_wr _ _ (d.val i) _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raw
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Diagonal matrices of active auxiliary endomorphisms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac

variable {N C : Ac.{0}} [Tensor N]
variable {G : Type} [AddCommGroup G] (R : Graded N G) {F : AF N C} (A : Active F)
variable {g h : G} {X Y : N}

theorem Graded.whisk_eta (Z X) :
    Z ◁ₐ (R.eta X).hom ≫ₐ (tAssoc _ _ _).inv = (R.eta (Z ⊗ₒ X)).hom := by
  rw [← (tAssoc Z X (R.v 0)).hom_isIso.cancel_right, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  rw [Graded.eta_hom,Graded.eta_hom,wl_seq,Mor.seq_assoc]
  have e := tAssoc_nat (aid Z) (aid X) R.unit.hom
  rw [tMap_aid] at e
  rw [e, ← Mor.seq_assoc]
  congr 1
  rw [← (tRUnit (Z ⊗ₒ X)).hom_isIso.cancel_left, raₐ% IsoA.hom_inv,
    ← tAssoc_tRUnit, Mor.seq_assoc, ← wl_seq, IsoA.hom_inv, tMap_aid, Mor.seq_aid]

namespace Car

theorem whiskL_pure (f : Mor (F X) (F Y)) (Z : N) :
    (pure R A f).whiskL Z = pure R A (A.wl Z f) := by
  apply ext
  rw [whiskL, arr_mk, arr_pure, arr_pure, A.wl_seq, A.wl_passive, Mor.seq_assoc,
    ← AF.map_seq, R.whisk_eta]

theorem whiskR_pure (f : Mor (F X) (F Y)) (Z : N) :
    (pure R A f).whiskR Z = pure R A (A.wr f Z) := by
  apply ext
  rw [whiskR, arr_mk, whiskL_pure, arr_pure, arr_pure, Mor.seq_assoc,
    ← raₐ% A.wr_braid, ← A.wr_passive, R.eta_nat A, ← raₐ% AF.map_seq, IsoA.hom_inv,
    AF.map_aid, Mor.aid_seq]

theorem whiskL_zero (Z : N) : (0 : Car R A g X Y).whiskL Z = 0 := by
  apply ext
  simp [whiskL]

theorem whiskR_zero (Z : N) : (0 : Car R A g X Y).whiskR Z = 0 := by
  apply ext
  simp [whiskR, whiskL_zero]

variable {R A}

theorem whiskL_regrade (f : Car R A g X Y) (e : g = h) (Z : N) :
    (f.regrade e).whiskL Z = (f.whiskL Z).regrade e := by cases e; rfl

theorem whiskR_regrade (f : Car R A g X Y) (e : g = h) (Z : N) :
    (f.regrade e).whiskR Z = (f.whiskR Z).regrade e := by cases e; rfl

end Car

namespace Ent

variable {x y : Atom N G}

theorem wl_zero (z) : (0 : Ent R A x y).wl z = 0 := by
  rw [wl, Car.whiskL_zero, Car.regrade_zero]

theorem wr_zero (z) : (0 : Ent R A x y).wr z = 0 := by
  rw [wr, Car.whiskR_zero, Car.regrade_zero]

theorem wl_ofEq (e : x.g = y.g) (f : Mor (F x.aux) (F y.aux)) (z : Atom N G) :
    (ofEq R A e f).wl z = ofEq R A (congrArg (z.g + ·) e) (A.wl _ f) := by
  rw [wl, ofEq, Car.whiskL_regrade, Car.whiskL_pure, Car.regrade_regrade, ofEq]

theorem wr_ofEq (e : x.g = y.g) (f : Mor (F x.aux) (F y.aux)) (z : Atom N G) :
    (ofEq R A e f).wr z = ofEq R A (congrArg (· + z.g) e) (A.wr f _) := by
  rw [wr, ofEq, Car.whiskR_regrade, Car.whiskR_pure, Car.regrade_regrade, ofEq]

end Ent

namespace Mat

variable {R A} {p : Pkt N G}

/-- The matrix is diagonal, with each diagonal entry
acting by the given auxiliary endomorphism (in the active category). -/
structure Shank (f : Mat R A p p)
    (d : ∀ j, Mor (F (p.term j).aux) (F (p.term j).aux)) : Prop where
  diag (j) : f.at j j = Ent.ofEq _ _ rfl (d j)
  off (j k) : j ≠ k → f.at j k = 0

variable {f : Mat R A p p} {d : ∀ j, Mor (F (p.term j).aux) (F (p.term j).aux)}

theorem Shank.wl (h : f.Shank d) (q : Pkt N G) :
    (f.wl q).Shank (fun ij => A.wl _ (d ij.2)) := by
  constructor
  · rintro ⟨i,j⟩
    rw [Mat.at, Mat.wl]
    simp only [onlyAt_same]
    rw [h.diag, Ent.wl_ofEq]
  · rintro ⟨i,j⟩ ⟨k,l⟩ he
    by_cases e : i = k
    · subst k
      rw [Mat.at, Mat.wl]
      simp only [onlyAt_same]
      rw [h.off j l (by rintro rfl; exact he rfl), Ent.wl_zero]
    simp only [Mat.at, Mat.wl, onlyAt_ne _ _ e]

theorem Shank.wr (h : f.Shank d) (q : Pkt N G) :
    (f.wr q).Shank (fun ij => A.wr (d ij.1) _) := by
  constructor
  · rintro ⟨j,i⟩
    rw [Mat.at, Mat.wr]
    simp only [onlyAt_same]
    rw [h.diag, Ent.wr_ofEq]
  · rintro ⟨j,i⟩ ⟨l,k⟩ he
    by_cases e : i = k
    · subst k
      rw [Mat.at, Mat.wr]
      simp only [onlyAt_same]
      rw [h.off j l (by rintro rfl; exact he rfl), Ent.wr_zero]
    simp only [Mat.at, Mat.wr, onlyAt_ne _ _ e]

end Mat
end OAI.NumberTheory.Langlands.LatticeModifications

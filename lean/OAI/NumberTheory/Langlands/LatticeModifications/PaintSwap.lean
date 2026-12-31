module

public import OAI.NumberTheory.Langlands.LatticeModifications.Payload
import OAI.NumberTheory.Langlands.LatticeModifications.Posture.Pen
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.Payload.Paint
import OAI.NumberTheory.Langlands.Active.ActiveBasic
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Interchange for tester payload actions

An active payload and a passive one can run past each other, with
swaps of auxiliary factors. Recycle entry-level interchange by
using posture charts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {X Y Z : N} {g h k : G}
variable {x y z : Atom N G} {p q r : Pkt N G}

namespace Posture

theorem read_seq (a : Posture x g X) (b : Posture y h Y) (c : Posture z k Z)
    (f : Ent R A x y) (d : Ent R A y z) :
    a.read c (f.seq d) = a.read b f ≫ₐ b.read c d := by
  simp only [read, Ent.eval_seq, Mor.seq_assoc]
  rw [← Mor.seq_assoc (F.map (b.iso R).inv), ← F.map_seq, IsoA.inv_hom, F.map_aid, Mor.aid_seq]

private theorem passive_regrade (c : Car R A h X Y) (e : h = k)
    (h₀ : ∃ t, c.arr = F.map t) : ∃ t, (c.regrade e).arr = F.map t := by subst k; exact h₀

theorem passive_write (a : Posture x g X) (b : Posture y k Y) (e : g + h = k)
    (d : Mor X (R.v h ⊗ₒ Y)) :
    ∃ t, (write R A a b (F.map d) e).arr = F.map t := by
  apply passive_regrade
  simp only [writeCar, Car.arr_mk, ← AF.map_seq]
  exact ⟨_,rfl⟩

end Posture

namespace Payload

open CategoryTheory.Langlands

open Posture

variable (A) {U V : N} {a b c d : G}
variable (f : Mor (F X) (F (R.v g ⊗ₒ Y))) (p : Mor U (R.v h ⊗ₒ V))

theorem interchange (e : a + g = b) (m : a + h = c) (n : b + h = d)
    (r : c + g = d) :
    act A (wr A f U) (R.mul e) ≫ₐ act A (wl A (F.map p) Y) (R.mul n) =
      act A (wl A (F.map p) X) (R.mul m) ≫ₐ act A (wr A f V) (R.mul r) := by
  let x := refl (G:=G) (N:=N) ⟨a,X⟩
  let y := refl (G:=G) (N:=N) ⟨b,Y⟩
  let u := refl (G:=G) (N:=N) ⟨0,U⟩
  let v := refl (G:=G) (N:=N) ⟨h,V⟩
  let s := write R A x y f e
  let t := write R A u v (F.map p) (zero_add h)
  have hs : x.Writes y f s := ⟨_,rfl⟩
  have ht : u.Writes v (F.map p) t := ⟨_,rfl⟩
  have comm : A.Commute s.arr t.arr := by
    obtain ⟨_,ep⟩ : ∃ k, t.arr = F.map k := passive_write ..
    rw [ep]
    exact .passive_right ..
  rw [← (hs.wr u (add_zero a) (add_zero b)).read, ← (hs.wr v m n).read,
    ← (ht.wl x (add_zero a) m).read, ← (ht.wl y (add_zero b) n).read,
    ← read_seq, ← read_seq, Ent.interchange s t comm]

def reeve {L K : N} (φ : Mor (F (L ⊗ₒ X)) (F (K ⊗ₒ Y))) (U : N) :
    Mor (F ((L ⊗ₒ U) ⊗ₒ X)) (F ((K ⊗ₒ U) ⊗ₒ Y)) :=
  F.map (tSwapRight ..).hom ≫ₐ A.wr φ U ≫ₐ F.map (tSwapRight ..).inv

private def turn (L U X : N) :
    IsoA (F ((L ⊗ₒ U) ⊗ₒ X)) (F (L ⊗ₒ (X ⊗ₒ U))) :=
  F.iso ((tSwapRight ..).trans (tAssoc ..))

private theorem turn_hom (L U X : N) :
    (turn (F:=F) L U X).hom = F.map ((tSwapRight ..).hom ≫ₐ (tAssoc ..).hom) := rfl

private theorem reeve_act (U : N) (e : a + g = b) :
    reeve A (act A f (R.mul e)) U ≫ₐ (turn ..).hom =
      (turn ..).hom ≫ₐ act A (wr A f U) (R.mul e) := by
  simp only [reeve, turn_hom, Mor.seq_assoc]
  rw [← F.map_seq (tSwapRight ..).inv,
    ← Mor.seq_assoc (tSwapRight ..).inv,IsoA.inv_hom,Mor.aid_seq,
    act_wr,F.map_seq,Mor.seq_assoc]

private theorem wr_turn (X : N) (m : a + h = c) :
    A.wr (act A (F.map p) (R.mul m)) X ≫ₐ (turn ..).hom =
      (turn ..).hom ≫ₐ act A (wl A (F.map p) X) (R.mul m) := by
  simp only [turn_hom, tSwapRight_assoc, F.map_seq, Mor.seq_assoc]
  rw [raₐ% act_wr, ← wl_via, act_via]
  simp only [Mor.seq_assoc]
  rw [← F.map_seq (_ ◁ₐ (tBraid ..).inv), ← wl_seq,IsoA.inv_hom,tMap_aid,F.map_aid,Mor.seq_aid]

theorem reeve_interchange (e : a + g = b) (m : a + h = c) (n : b + h = d)
    (r : c + g = d) :
    reeve A (act A f (R.mul e)) U ≫ₐ A.wr (act A (F.map p) (R.mul n)) Y =
      A.wr (act A (F.map p) (R.mul m)) X ≫ₐ reeve A (act A f (R.mul r)) V := by
  apply (turn ..).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc (A.wr _ _), wr_turn, reeve_act,
    raₐ% reeve_act, raₐ% wr_turn, interchange A f p e m n r]

end Payload

end OAI.NumberTheory.Langlands.LatticeModifications

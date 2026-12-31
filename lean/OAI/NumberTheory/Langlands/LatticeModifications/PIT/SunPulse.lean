module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Coin shots; scalar pulses

Bridge the slight grading cast when the word is empty.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open CategoryTheory.Langlands

open Supply
open scoped Ac

variable {I : Type} {M : Machine I}

theorem Batch.text_empty (M : Machine I) : Batch.text M (fun _ => ∅) = Batch.unit M.N := by
  apply funext
  intro i
  dsimp [Batch.text, Batch.word]
  rw [deg_empty]
  rfl

private def Sun.genCar (s : Sun M) (g : Grade) (e : 0 = g) (i : I) (j : M.Mask i) :
    Car (M.R i) (M.bench i).A g (tUnit _) (tUnit _) :=
  Car.mk ((s.active i j ≫ₐ (M.bench i).F.map
      (castArrow rfl (congrArg _ e) (M.R i).unit.hom)) ≫ₐ (M.bench i).F.map (tLUnit _).inv)

private theorem Sun.genCar_zero (s : Sun M) (i : I) (j : M.Mask i) :
    s.genCar 0 rfl i j = Car.pure _ _ (s.active i j) := by
  unfold genCar Car.pure
  rw [Mor.seq_assoc, ← AF.map_seq, Graded.eta_hom,
    tLUnit_inv_nat, tLUnit_tUnit]
  rfl

private def Sun.genShot (s : Sun M) (g : Grade) (e : 0 = g) :
    Shot M (fun _ => Pkt.atom g (tUnit _)) :=
  fun i j => fun _ _ => (s.genCar g e i j).regrade (sub_zero _).symm

private theorem Sun.genShot_eq (s : Sun M) (g : Grade) (e : 0 = g) :
    HEq s.shot (s.genShot g e) := by
  subst g
  apply heq_of_eq
  apply funext
  intro i
  apply funext
  intro j
  apply funext
  intro
  apply funext
  intro
  dsimp [shot, genShot]
  rw [s.genCar_zero]

theorem Sun.heq_shot (s : Sun M) : HEq s.shot (Pulse.shot s.pulse) :=
  s.genShot_eq _ deg_empty.symm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

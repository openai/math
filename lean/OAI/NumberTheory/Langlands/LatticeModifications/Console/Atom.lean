module

public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Evaluation at a shifted grade
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable (R : Graded N G)

abbrev rack (x : Atom N G) (v : G) : N := x.aux ⊗ₒ R.v (x.g + v)

/-- Grade multiplication on the right. -/
def button (x : Atom N G) {v d z : G} (h : v + d = z) :
    Mor (rack R x v ⊗ₒ R.v d) (rack R x z) :=
  R.join x.aux (by rw [add_comm, add_assoc, h])

abbrev cell (N : Ac.{0}) [Tensor N] (v : G) : Atom N G := ⟨-v, tUnit N⟩

theorem button_cell {v d z : G} (h : v + d = z) :
    (button R (cell N v) h).IsIso := by
  have e (X : N) (g k : G) (p : d + g = k) (q : g = 0) : (R.join X p).IsIso := by
    subst g
    have s : k = d := p.symm.trans (add_zero _)
    cases s.symm
    let i := (tRight (R.v d)).iso (R.eta X)
    have b : i.hom ≫ₐ R.join X p = aid _ := R.join_right ..
    rw [i.hom_seq_eq_iff, Mor.seq_aid] at b
    rw [b]; exact i.inv_isIso
  exact e _ _ _ _ (neg_add_cancel v)

variable {R} {F : AF N C} {A : Active F}
variable {x y : Atom N G}

def fire (v : G) (f : Ent R A x y) :
    Mor (F (rack R x v)) (F (rack R y v)) :=
  f.act (by rw [add_right_comm, add_sub_cancel])

/-- Active wires transport the button map. -/
theorem fire_button {v d z : G} (h : v + d = z) (f : Ent R A x y) :
    A.wr (fire v f) (R.v d) ≫ₐ F.map (button R y h) =
      F.map (button R x h) ≫ₐ fire z f := by
  simp only [button, fire, Car.act, A.wr_seq, A.wr_passive,
    Mor.seq_assoc, ← F.map_seq]
  have s : d + (x.g + v) = x.g + z := by rw [add_comm, add_assoc, h]
  rw [← R.join_assoc _ s (by rw [add_right_comm, add_sub_cancel]),
    F.map_seq, raₐ% R.join_nat]

private theorem free_aux (R : Graded N G) (A : Active F)
    (X : N) (g : G) (q : g = 0) :
    ∃ i : IsoA (F X) (F (X ⊗ₒ R.v g)), ∀ (Y : N) (h k : G) (p : g + h = k),
      Function.Bijective (fun f : Car R A h X Y => i.hom ≫ₐ f.act p) := by
  subst g
  refine ⟨F.iso (R.eta X), fun Y h k p => ?_⟩
  have s : h = k := (zero_add h).symm.trans p
  cases s
  change Function.Bijective (fun _ => F.map (R.eta X).hom ≫ₐ _)
  simp only [Car.eta_act]
  exact Function.bijective_id

theorem fire_free (R : Graded N G) (A : Active F) (v : G) :
    ∃ i : IsoA (F (tUnit N)) (F (rack R (cell N v) v)), ∀ x,
      Function.Bijective (fun f : Ent R A (cell N v) x => i.hom ≫ₐ fire v f) := by
  obtain ⟨i,hi⟩ := free_aux R A (tUnit N) _ (neg_add_cancel v)
  exact ⟨i, fun _ => hi ..⟩

/-- Rotate the spectator of a context to the right. -/
def rotate (R : Graded N G) (x z : Atom N G) :
    IsoA ((x.mul z).val R) (rack R x z.g ⊗ₒ z.aux) :=
  (tAssoc ..).trans <| ((IsoA.refl _).tensor (tBraid ..)).trans (tAssoc ..).symm

theorem rotate_fire (z : Atom N G) (f : Ent R A x y) :
    (f.wr z).eval ≫ₐ F.map (rotate R y z).hom =
      F.map (rotate R x z).hom ≫ₐ A.wr (fire z.g f) z.aux := by
  rw [Ent.eval, Ent.wr, Car.act_regrade]
  simp only [fire, Car.act, Car.whiskR, Car.whiskL, Car.arr_mk, Graded.join, rotate,
    IsoA.trans_hom, IsoA.symm_hom,
    Atom.mul, Atom.val, rack]
  streams A [(tBraid ..).hom] <;> strings

end OAI.NumberTheory.Langlands.LatticeModifications.Console

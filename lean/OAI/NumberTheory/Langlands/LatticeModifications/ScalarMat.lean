module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raw
public import OAI.NumberTheory.Langlands.TensorScalar
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcBasic

/-! Central passive scalar acting on entries. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
    (R : Graded N G) {F : AF N C} (A : Active F)
    (a : Mor (tUnit N) (tUnit N))

include A in
lemma active_scalar_nat {X Y : N} (f : Mor (F X) (F Y)) :
    F.map (tScalar a X) ≫ₐ f = f ≫ₐ F.map (tScalar a Y) := by
  have s (Z : N) :
      F.map (tRUnit Z).hom ≫ₐ F.map (tScalar a Z) =
      F.map (Z ◁ₐ a) ≫ₐ F.map (tRUnit Z).hom := by
    rw [← F.map_seq, tScalar_slide_right, F.map_seq]
  rw [← (F.map_isIso (tRUnit X).hom_isIso).cancel_left,
    ← Mor.seq_assoc, s, Mor.seq_assoc, ← A.wr_unit f, ← Mor.seq_assoc,
    ← A.wr_natural, Mor.seq_assoc, ← s, ← Mor.seq_assoc, A.wr_unit, Mor.seq_assoc]

namespace Ent

def glimmer (x : Atom N G) : Ent R A x x :=
  Ent.ofEq _ _ rfl (F.map (tScalar a _))

lemma eval_glimmer (x : Atom N G) :
    (glimmer R A a x).eval = F.map (tScalar a (x.val R)) := by
  rw [eval, glimmer, ofEq, Car.act_regrade, Car.act_pure, A.wr_passive,
    ← tScalar_tensor_left]
  rfl

lemma glimmer_nat {x y : Atom N G} (f : Ent R A x y) :
    (glimmer R A a x).seq f = f.seq (glimmer R A a y) := by
  simp only [seq, glimmer, ofEq, Car.regrade_thenTo, Car.thenTo_regrade]
  apply Car.ext
  rw [Car.arr_thenTo, Car.arr_thenTo, Car.act_pure, A.wr_passive,
    ← tScalar_tensor_left, Car.arr_pure, Mor.seq_assoc, Car.eta_act]
  exact active_scalar_nat A ..

end Ent

namespace Mat

def glimmer (p : Pkt N G) : Mat R A p p :=
  rows (fun i => i) (fun i => Ent.glimmer R A a (p.term i))

lemma glimmer_same (p : Pkt N G) (i) :
    (glimmer R A a p).at i i = Ent.glimmer R A a (p.term i) :=
  rows_same (fun i => i) (fun _ => Ent.glimmer _ _ _ _) i

lemma glimmer_ne (p : Pkt N G) {i j} (h : i ≠ j) :
    (glimmer R A a p).at i j = 0 :=
  rows_ne (fun i => i) _ h

lemma glimmer_nat {p q : Pkt N G} (f : Mat R A p q) :
    (glimmer R A a p).seq f = f.seq (glimmer R A a q) := by
  have h : glimmer R A a q =
      cols (fun i => i) (fun i => Ent.glimmer R A a (q.term i)) :=
    eq_cols _ _ _ (glimmer_same R A a _) (fun _ _ h => glimmer_ne _ _ _ _ h.symm)
  apply Mat.ext
  intro i j
  rw [h, glimmer, rows_seq_at, seq_cols_at]
  exact Ent.glimmer_nat ..

private lemma is_glimmer (p : Pkt N G) :
    (glimmer R A a p).Shank (fun _ => F.map (tScalar a _)) :=
  ⟨glimmer_same R A a _, fun _ _ => glimmer_ne R A a _⟩

lemma wl_glimmer (p q : Pkt N G) :
    (glimmer R A a q).wl p = glimmer R A a (p.mul q) := by
  have h := (is_glimmer R A a q).wl p
  apply eq_rows
  · intro i
    rw [h.diag, A.wl_passive, ← tScalar_tensor_right]
    rfl
  · exact h.off

lemma wr_glimmer (p q : Pkt N G) :
    (glimmer R A a p).wr q = glimmer R A a (p.mul q) := by
  have h := (is_glimmer R A a p).wr q
  apply eq_rows
  · intro i
    rw [h.diag, A.wr_passive, ← tScalar_tensor_left]
    rfl
  · exact h.off

end Mat
end OAI.NumberTheory.Langlands.LatticeModifications

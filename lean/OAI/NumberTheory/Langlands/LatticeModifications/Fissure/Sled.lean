module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Barge
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! # Packet helpers -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure
open PIT Supply
open scoped Ac

theorem push_sup {C : Ac} [Abel C] {X Y : C} (f : Mor X Y)
    {J : Type} (s : Finset J) (u : J → Sb X) :
    f.push (s.sup u) = s.sup (fun j => f.push (u j)) := by
  apply eq_of_forall_ge_iff
  intro t
  simp only [Mor.push_le_iff, Finset.sup_le_iff]

theorem swing_atom {I : Type} {M : Machine I} {i : I} {p : Lamps M}
    (Q : Plate p) (x : Atom (M.N i) Grade) (r : Slip M i) {a} (e : deg a = x.g) :
    Q.atom i x r =
      ((p i).eval.map ((M.R i).swing x e)).push ((p i).wr (Q.signed i a r) x.aux) := by
  obtain rfl : word x = a := word_of e
  rw [Plate.atom, M.orient_eq _ _ e]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure

module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult
public import OAI.NumberTheory.Langlands.LatticeModifications.PktPerm
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.MulLaw
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.NumberTheory.Langlands.AbelBipro

/-! Symmetry of wire multiplication. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

namespace Graded

open CategoryTheory.Langlands

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable (R : Graded N G) {F : AF N C} (A : Active F)

private lemma move {x y : Atom N G} (m : x.g = y.g) {g h : G} (e : g + h = x.g)
    (k : Mor x.aux y.aux) :
    F.map (x.aux ◁ₐ R.mul e) ≫ₐ (Ent.ofEq R A m (F.map k)).eval =
      F.map (k ⊗ₐ R.mul (e.trans m)) := by
  obtain ⟨a, X⟩ := x
  obtain ⟨b, Y⟩ := y
  change a = b at m
  subst b
  unfold Ent.eval Ent.ofEq
  rw [Car.act_regrade, Car.act_pure, Active.wr_passive, ← F.map_seq, wl_seq_wr]

lemma knot_braid (x y : Atom N G) (m : (x.mul y).g = (y.mul x).g) :
    F.map (R.knot x y) ≫ₐ
      (Ent.ofEq R A m (F.map (tBraid x.aux y.aux).hom)).eval =
    F.map ((tBraid ..).hom ≫ₐ R.knot y x) := by
  unfold knot
  erw [F.map_seq, Mor.seq_assoc, R.move A m (rfl : x.g + y.g = _) _, ← F.map_seq,
    ← Mor.seq_assoc (tBraid ..).hom, ← tInterchange_braid, Mor.seq_assoc _ (_ ⊗ₐ _),
    tMap_seq_tMap, Mor.seq_aid, R.braid _ (rfl : y.g + x.g = _)]

end Graded

lemma PIT.Machine.mult_braid {I : Type} (M : Machine I) (i : I)
    (p q : Pkt (M.N i) Grade) :
    (M.bench i).F.map (M.mult i p q) ≫ₐ M.fire i ((PktPerm.braid p q).hom _ _) =
    (M.bench i).F.map ((tBraid ..).hom ≫ₐ M.mult i q p) := by
  apply ((M.bench i).F.mapBipro (M.pairData i p q)).ext_out
  rintro ⟨j,k⟩
  let w := (M.bench i).F.map (M.into i p j ⊗ₐ M.into i q k)
  change w ≫ₐ _ = w ≫ₐ _
  unfold w PktPerm.hom
  conv =>
    rhs
    rw [← AF.map_seq, ← Mor.seq_assoc, tBraid_nat, Mor.seq_assoc, M.into_mult,
      ← Mor.seq_assoc, AF.map_seq]
  rw [← Mor.seq_assoc, ← AF.map_seq, M.into_mult, AF.map_seq, Mor.seq_assoc,
    M.into_fire_rows, ← Mor.seq_assoc]
  exact congrArg (· ≫ₐ _)
    ((M.R i).knot_braid (M.bench i).A (p.term j) (q.term k)
      ((PktPerm.braid p q).degree (j,k)))

end OAI.NumberTheory.Langlands.LatticeModifications

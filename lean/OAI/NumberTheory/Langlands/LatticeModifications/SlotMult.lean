module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stays
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult
import OAI.NumberTheory.Langlands.LatticeModifications.MulLaw

/-! Wire multiplication is an iso across separate staying sets. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Filter

namespace Graded

variable {N : Ac.{0}} {G : Type} [Tensor N] [AddCommGroup G]
    (R : Graded N G) {g h : G}

lemma mul_zero_left_isIso (e : 0 + g = h) : (R.mul e).IsIso := by
  obtain rfl : g = h := (zero_add _).symm.trans e
  refine Mor.IsIso.of_seq_right ?_ ((tRight (R.v g)).map_isIso R.unit.hom_isIso)
  change (_ ▷ₐ _ ≫ₐ _).IsIso
  rw [R.lunit]
  exact (tLUnit _).hom_isIso

lemma mul_zero_right_isIso (e : g + 0 = h) : (R.mul e).IsIso := by
  rw [R.braid e ((add_comm ..).trans e)]
  exact (tBraid ..).hom_isIso.seq (R.mul_zero_left_isIso _)

end Graded

namespace PIT.Machine

variable {I : Type} (M : Machine I) (i : I) {p q : Pkt (M.N i) Grade}
    {x y : Finset ℕ}

lemma mult_isIso (solo : (M.R i).SoloSlot) (d : Disjoint x y)
    (a : p.Stays x) (b : q.Stays y) : (M.mult i p q).IsIso :=
  M.mult_isIso_of_knot i p q fun j k =>
    (M.R i).knot_isIso _ _ (solo d (a j) (b k) _)

lemma mult_atom_zero_left (X : M.N i) (p : Pkt (M.N i) Grade) :
    (M.mult i (.atom 0 X) p).IsIso :=
  M.mult_isIso_of_knot i _ _ fun _ _ =>
    (M.R i).knot_isIso _ _ ((M.R i).mul_zero_left_isIso _)

lemma mult_atom_zero_right (p : Pkt (M.N i) Grade) (X : M.N i) :
    (M.mult i p (.atom 0 X)).IsIso :=
  M.mult_isIso_of_knot i _ _ fun _ _ =>
    (M.R i).knot_isIso _ _ ((M.R i).mul_zero_right_isIso _)

lemma SoloSlot.mult {M : Machine I} {U : UFrame I} {p q : Batch M.N}
    (solo : M.SoloSlot U) (d : Disjoint x y) (a : p.Stays U x) (b : q.Stays U y) :
    ∀ᶠ i in U.f, (M.mult i (p i) (q i)).IsIso :=
  (Eventually.and solo (Eventually.and a b)).mono fun i h =>
    M.mult_isIso i h.1 d h.2.1 h.2.2

end PIT.Machine
end OAI.NumberTheory.Langlands.LatticeModifications

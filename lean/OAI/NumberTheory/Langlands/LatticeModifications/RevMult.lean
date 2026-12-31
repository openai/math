module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RevWire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult

/-!
# Wire multiplication under a revision (cf. `PIT.RevWire`)
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

lemma Graded.Covers.knot {α : Type} {N : Ac} [Tensor N] {r r' : Graded N (α → ℤ)}
    {B : Finset α} (e : r.Covers r' B) (x y : Atom N (α → ℤ)) (hx : Housed B x.g) (hy : Housed B y.g) :
    ArrowEq (r.knot x y) (r'.knot x y) := by
  unfold Graded.knot
  refine ArrowEq.seq ?_ ((e.mul _ hx hy).wl rfl)
  unfold Atom.val
  rw [e.obj hx, e.obj hy]
  exact .rfl

private lemma matchLift {N : Ac} {I : Type} [Finite I] {X X' : N} {Y Y' : I → N}
    (x : X = X') (y : Y = Y')
    {f : ∀ i, Mor X (Y i)} {g : ∀ i, Mor X' (Y' i)}
    (e : ∀ i, ArrowEq (f i) (g i)) :
    ArrowEq (bipro.lift f) (bipro.lift g) := by
  cases x; cases y
  rw [funext (fun i => (e i).eq)]
  exact .rfl

open Supply PIT PIT.Machine
lemma PIT.Machine.same_mult {I : Type} {M : Machine I} {R : M.Revision}
    {i : I} {B : Tokens} (e : (M.R i).Covers (R i) B)
    {p q : Pkt (M.N i) Grade} (x : p.Housed B) (y : q.Housed B) :
    ArrowEq (M.mult i p q) ((M.revise R).mult i p q) := by
  apply matchLift _ (same_summands e (x.mul y))
  · intro j
    exact ((same_off e x j.1).tensor (same_off e y j.2)).seq
      (e.knot _ _ (x _) (y _))
  · exact congrArg₂ _ (same_wire e x) (same_wire e y)

end OAI.NumberTheory.Langlands.LatticeModifications

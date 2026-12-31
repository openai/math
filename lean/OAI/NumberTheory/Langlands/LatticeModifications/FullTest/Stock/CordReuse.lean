module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.FullTestCubes
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Runs of ordinary repetitions follow from legality of vertices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG Cube Filter

variable {n : ℕ}

private lemma every (X : Board M Idle n) (comm : X.Comm S.U) (r : Region M)
    (step : ∀ a b (e : Edge a b), (X.map e.le).Uses S.U r)
    {a b} (g : a ≤ b) : (X.map g).Uses S.U r := by
  induction z : codim a using Nat.strong_induction_on generalizing a with
  | h k ih =>
    rcases eq_or_ne a b with rfl|ne
    · exact MX.uses_id.congr (comm.id a).symm
    obtain ⟨j,d⟩ : ∃ j, a j ≠ b j := not_forall.mp fun e => ne (funext e)
    have t : a j < b j := lt_of_le_of_ne (g j) d
    have y : a j = false ∧ b j = true := by
      revert t; cases a j <;> cases b j <;> decide
    let c : Vtx n := Function.update a j true
    have e : Step a c j :=
      ⟨y.1, Function.update_self .., fun i h => (Function.update_of_ne h ..).symm⟩
    have le : c ≤ b := by
      intro i
      rcases eq_or_ne i j with rfl|h
      · rw [y.2,e.tgt]
      · rw [← e.same i h]; exact g _
    have lt : codim c < k := z ▸ Nat.lt_of_succ_le (le_of_eq e.edge.codim.symm)
    exact ((step _ _ e.edge).seq (ih _ lt le rfl)).congr (comm.seq ..)

variable {q : Motion M n} {c : Convoy M Idle n}
variable (oneMask : ∀ i, Subsingleton (M.Mask i))
variable (cord : S.Cord q c.fee) (cast : S.Cast c)
variable (reuse : ∀ᶠ i in S.U.f, ∀ j, c.hop i j = q i)
include oneMask cord cast reuse

/-- In particular such repetitions have disjoint matrix supports for products. -/
theorem Cord.support (r : Region M) {a b} (g : a ≤ b) :
    (c.board.map g).Uses S.U r := by
  apply every _ cast.comm
  obtain ⟨_,_,_,Y,_,f,e,_⟩ := cord
  let G : Guard M := .ofRegion r
  have good : G.Good S.U := Guard.good_ofRegion _
  intro a b d
  change G.OK _ _
  filter_upwards [e,reuse,good] with i t h v j k l
  rcases eq_or_ne k l with rfl|z
  · rw [Upper.convoy_at]
    refine Guard.accepts_regrade (v.whisk ?_ _) _
    rw [h k,(oneMask i).allEq j (S.v.mask i)]
    obtain ⟨_,w⟩ := t a b d
    change G.accepts i ((q i).act (S.v.mask i) d.le)
    rw [w]
    exact Guard.accepts_regrade
      (Stored.Supports.seq ((M.bench i).s.supports_passive ..)
        ((M.bench i).s.supports_passive ..)) _
  · rw [show ((c.board.map d.le).val i j).at k l = 0 from Mat.rows_ne _ _ z]
    exact v.zero ..

private lemma cordGo {a b} (g : a ≤ b) :
    S.book.Go false (c.board.obj a) (c.board.obj b) (c.board.map g) := by
  refine go ?_ (Cord.support oneMask cord cast reuse _ g)
  have x := codim_anti g
  have le : level a ≤ level b := by
    have y := level_add_codim a
    have z := level_add_codim b
    omega
  obtain ⟨_,_,_,_,r,_⟩ := cord
  exact add_le_add le_rfl (nsmul_le_nsmul_left r.nonneg le)

theorem Cord.runs (ok : ∀ v, S.OK (c.board.obj v)) :
    S.book.Runs c.board :=
  cast.runs ok (fun g => cordGo oneMask cord cast reuse g)

theorem Cord.runsL (ok : ∀ v, S.OKL (c.board.obj v)) :
    S.bookL.Runs c.board :=
  cast.runsL ok (fun g => goL.mp (cordGo oneMask cord cast reuse g))

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

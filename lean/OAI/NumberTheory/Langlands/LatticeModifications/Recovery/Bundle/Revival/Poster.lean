module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Revival
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Lifts
import OAI.NumberTheory.Langlands.Euler.Chain

/-!
# The recovery poster

Recovery identifies the **whole** χ polynomial of a revived
object, even in the additional price variables, simply by projecting
to widths. In particular any quiet direction on Ward gives a quiet
direction on the whole Finale.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle

open _root_.CategoryTheory DG Lab Euler Wall

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} {b : Bundle U Q}
    {f : (A.sec m).C ⟶ b.mixFlat.C} {l : (A.sec m).C ⟶ b.merger.C}
    (v : b.Revival f l) (h : Q.Healthy)
    (a : (A.sec m).Staffed) (t : b.merger.Staffed)

include v h a t

lemma Revival.poster (X) :
    b.merger.P.χ (l.obj X) = pull 0 Q.width ((A.sec m).P.χ X) := by
  refine Q.cone.ext_on_tube fun z hz => ?_
  rw [eval_pull, map_neg, zero_add, ← t.bench.charge hz,
    ← a.bench.charge (interior_width h hz), (v.runs hz).charge, Complex.ofReal_one, one_mul]

lemma Revival.pull_χ (X) :
    Q.dir.old.pull (b.merger.P.χ (l.obj X)) = (A.sec m).P.χ X := by
  refine (orthant σ).ext_on_tube fun z _ => ?_
  rw [Route.eval_pull, v.poster h a t, eval_pull, map_neg, zero_add, width_old h]

theorem Revival.quiet {w : Q.ι → ℂ}
    (g : ∀ X, b.sun.Ward X → diff (dir w) (b.merger.P.χ X) = 0) :
    (A.sec m).P.Quiet (Q.width w) := by
  intro X
  refine (orthant σ).ext_on_tube fun z _ => ?_
  have p := g _ (v.ward X)
  rw [v.poster h a t, diff_pull, pushDir_dir] at p
  have e := congrArg (MvPolynomial.eval (-(Q.dir.old z))) p
  rwa [eval_pull, map_neg, zero_add, width_old h, map_zero] at e

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle

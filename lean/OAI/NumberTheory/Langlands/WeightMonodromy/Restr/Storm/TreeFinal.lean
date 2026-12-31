module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Collision
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Tree.Window
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SplitFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Tree.Root
import OAI.NumberTheory.Langlands.FinPlace.PhaseValid
import OAI.NumberTheory.Langlands.ContactSumClosure
import OAI.NumberTheory.Langlands.PNT.Disc

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

/-!
# Addition of label jets

Supply the contact tree argument with its geometric inputs (sharp binary
split etc.). Bound the numerical parameters by the log root discriminant.
-/

open Packet Thick Fold

theorem addition {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
    {A : Source s Ω D} {L : Panel.Law Ω} {C : Chart A}
    (hA : A.Good L) (hC : C.Law) (v : FinPlace P) :
    Addition C v := by
  intro ν U w l u fits vu hw hlu b hd hcost
  have := localContactSum
  have := PNT.pDiffLaws
  have vp := (r.basePlace v).phaseData_valid
  have short := vu.short.trans (le_trans (by norm_num) vp.L_bound)
  obtain ⟨le, size, each, loss, deep⟩ :=
    Tree.window C v ν U w l u hw.le vp (r.basePlace v).phaseData_ultrametric
      ⟨vu.lt, short, vu.labels, vu.row⟩
      (Split.chart hA hC fits hd hcost hw.le (sub_nonneg.mpr hlu))
  refine ⟨le, size, each, loss, ?_, Tree.bill_bound _ _ _ vu.lt.le, ?_⟩
  · intro h
    apply deep
    refine ⟨le_rfl, fun g hg j hj => ?_⟩
    rw [zero_add]
    exact h g hg j hj
  · intro h g _ j hj
    exact (Tree.deep_bound (r.basePlace v) U hw.le g j hj).trans h

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

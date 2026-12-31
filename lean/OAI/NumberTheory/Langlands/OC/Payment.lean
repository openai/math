module

public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.OC.BudgetBasic
public import OAI.NumberTheory.Langlands.PlacesBoxBound
import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize
import OAI.NumberTheory.Langlands.OC.BudgetApprox
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.OC.MatBasic

/-!
Instruments for any degree-zero budget, on any coordinate space.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

variable {s : Scale} {F : LField}

/-- An invertible payment for a budget. -/
structure Payment (X : Space s) (m : Divisor s F) where
  forward : Mat X X F
  back : Mat X X F
  right : forward.seq back = .id _
  left : back.seq forward = .id _
  budget : forward.Budget m
  returnBudget : back.Budget (-m)

namespace Payment

variable {B : Base} (r : Realization s B) (A : Wire s)
variable {m : Divisor s F} (p : Payment A.space m)

def iso : IsoA (r.obj A).gen (r.obj A).gen where
  hom := r.map A A p.forward
  inv := r.map A A p.back
  hom_inv := by
    rw [← (r.good F).seq p.budget.admissible p.returnBudget.admissible, p.right, (r.good F).id]
  inv_hom := by
    rw [← (r.good F).seq p.returnBudget.admissible p.budget.admissible, p.left, (r.good F).id]

theorem exists_payment [AdeleBoxBound] (X : Space s) (h : m.deg = 0) :
    Nonempty (Payment X m) := by
  classical
  obtain ⟨x, hn, b⟩ := Divisor.exists_scalar h.ge
  have k := b.admissible.budget_inv
  rw [b.eq (Mat.scalar_ne (.of_forall hn)) h.le] at k
  have pay := b.smul (Mat.budget_id F X)
  have ret := k.smul (Mat.budget_id F X)
  rw [add_zero] at pay ret
  have smul (a : s.ι → F) (f : Mat X X F) (i) : (a • f) i = a i • f i := rfl
  refine ⟨⟨_,_,?_,?_,pay,ret⟩⟩ <;>
    funext i <;>
    rw [Mat.seq_apply, smul, smul, Mat.id_apply] <;>
    simp [smul_smul, hn]

end Payment

theorem Divisor.exists_transfer (s : Scale) (v : Place F) (t : ℝ) :
    ∃ m : Divisor s F, m.deg = 0 ∧ m.coeff v = t := by
  obtain ⟨w,h⟩ := exists_ne v
  refine ⟨.single s v t - .single s w (v.weight * t / w.weight), ?_, ?_⟩
  · simp [mul_div_cancel₀ _ w.weight_pos.ne']
  · simp [coeff_single_ne _ h.symm]

end OAI.NumberTheory.Langlands.OC

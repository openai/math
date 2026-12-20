module
public import OAI.NumberTheory.RankCircuits.Rich.Plots
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Sqrt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
set_option synthInstance.maxSize 4096
variable {g : Scale} {A : Arena g}

namespace Pt
variable {I : NSA.Obj.{3}} {v : I → A.Obj} {x y : ∀ i, (v i).Pt} {t : I → g.R}

@[rich] theorem penalty_d (hx : Richly x) (hy : Richly y) :
    Penalty (fun i => (x i).d (y i)) := by
  unfold d
  apply Penalty.sqrt
  · intro i; rw [← d_sq_pair]; exact sq_nonneg _
  · rich

@[rich] theorem penalty_norm (hx : Richly x) : Penalty (fun i => (x i).norm) := by
  have := petit_ambient hx
  unfold norm; rich

@[rich] theorem penalty_tail (hx : Richly x) (hy : Richly y) (ht : Petit t) :
    Penalty (fun i => (x i).tail (y i) (t i)) := by unfold tail; rich

end Pt
end OAI.NumberTheory.RankCircuits.Arena

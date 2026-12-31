module

public import OAI.NumberTheory.Langlands.LMS.Stage.Slice.Reflect
import OAI.NumberTheory.Langlands.LMS.Stage.PlotLaw
import OAI.NumberTheory.Langlands.LMS.Stage.Minimizer
import OAI.NumberTheory.Langlands.EN.WorldCost

/-!
# Optimizers identical even through extension

Reflecting slice. First, ambient proximal optimizers for refs
in the slice belong to it: they are centered and could therefore be
replaced by competitors in the slice, necessarily coincident. Further,
they remain optimal in extensions since any better optimum (which is
again centered) could also be pulled back. For plot references,
the ambient optimizer is parallel too and thus in plot range; hence it's
the image of the world optimizer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n} {K : LabelKit}
  {A B : Lab K}
  {a : S.Anchor K} {R : Slice a}
  {D : Ac.{0}} [Tensor D] [Rows D] {T : Stage D n}

variable {r : RefSpec V}

theorem Jump.obj_le (j : Jump S T) {U : Row C} (z : S.Refs r U)
    (hz : ∀ i, (S.sys _).Centered (z i)) {x : S.G U} (hx : S.G.Centered x) :
    obj (T.cost r (fun i => j.map _ (z i))) (j.map .gen x) ≤ obj (S.cost r z) x := by
  have h (i) := j.J_map _ hx (hz i)
  rw [obj, obj, T.cost_eq, S.cost_eq, j.norm .gen hx]
  simp_rw [h]
  exact add_le_add (add_le_add (j.h_le hx) le_rfl) le_rfl

variable [JTheory.{0}] [HaveHeight.{0,0}]

namespace Slice

theorem Reflects.keep_minimizer (h : R.Reflects) (hr : r.Valid n)
    (z : S.Refs r (a.reg.row A)) (hz : ∀ i, R.keep _ (z i)) :
    R.keep .gen (S.minimizer r z) := by
  have hc := S.centered_minimizer hr z (fun i => R.centered (hz i))
  obtain ⟨y, hy, he⟩ := h.self.prox r z hz hc
  rw [← (S.isHN hr z).unique he]
  exact hy

theorem Pulls.map_minimizer {j : Jump S T} (h : R.Pulls j) (hr : r.Valid n)
    (z : S.Refs r (a.reg.row A)) (hz : ∀ i, R.keep _ (z i)) :
    j.map .gen (S.minimizer r z) = T.minimizer r (fun i => j.map _ (z i)) := by
  have hc (i) := R.centered (hz i)

  obtain ⟨y, _, he⟩ := h.prox r z hz
    (T.centered_minimizer hr _ (fun i => j.centered _ (hc i)))
  apply (T.isHN hr _).unique
  exact (j.obj_le z hc (S.centered_minimizer hr z hc)).trans
    (((S.isHN hr z).min y).trans he)

end Slice

namespace Plot

theorem map_minimizer (M : Plot R) [WorldLaw M.W] (h : R.Reflects)
    (hr : r.Valid M.W.wt) (z : M.W.Refs r A) :
    M.map .gen (M.W.minimizer r z) = S.minimizer r (fun i => M.map _ (z i)) := by
  have hr' : r.Valid n := M.wt ▸ hr
  have hk := h.keep_minimizer hr' _ (fun i => M.keep _ (z i))
  have hp := S.parallel_minimizer hr' a _ (fun i => M.parallel _ (z i))
  obtain ⟨x, he⟩ := (M.mem_range .gen).mpr ⟨hk, hp⟩
  apply (S.isHN hr' _).unique
  rw [← he, obj, obj, M.cost_map, M.cost_map, M.norm_map, M.norm_map]
  exact (M.W.isHN hr z).min x

end Plot
end OAI.NumberTheory.Langlands.LMS.Stage

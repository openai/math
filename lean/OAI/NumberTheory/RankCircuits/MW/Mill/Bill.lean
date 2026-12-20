/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Mill.Core
public import OAI.NumberTheory.RankCircuits.MW.Mill.Record

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale}
open Tally Book Book.Label IPred
variable {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X : C.Obj}

namespace Mill

open scoped Bounds
set_option linter.unusedSectionVars false

variable (z : Mill B X)

/-- Telescoping potential. -/
def pot (δ t : G.R) (U : X.Sub) :=
  z.F U + t * (z.Q U - z.Q ⊤) - δ * z.p * B.len U
@[legal] theorem legal_pot : Legal z.pot := by unfold pot; legal

variable [z.Good]

theorem pot_step (δ t : G.R) {U V : X.Sub}
    (best : z.Best t U) (best' : z.Best (t+δ) V)
    (u : z.a.Cheap U) (v : z.a.Cheap V) (h : U ≤ V) :
    z.pot δ (t+δ) V - z.pot δ t U ≤ₐ[B.r] δ * (z.Q V - z.Q ⊤) := by
  have f := (z.sweep best u v h).mul_right_nonneg
    (inv_nonneg.mpr z.T_pos.le) (by trop)
  have g := (best' U).mul_left_nonneg z.p_pos.le Good.p_mod
  unfold score at f
  unfold value at g
  unfold pot F Q
  trop +ring only [f,g]


namespace Stairs
variable {z} {d : Dial G} {δ : G.R} (st : z.Stairs d δ) (step : z.Step d δ)
include step

theorem cheap (i : d.points) : z.a.Cheap (st.cut i) :=
  (st.best i).cheap (step.mod i)

theorem pot_total :
    z.pot δ (δ*d.N) ⊤ - z.pot δ 0 ⊥ ≤ₐ[B.r]
      δ * d.N * avg (fun i => z.Q (st.cut (d.right i)) - z.Q ⊤) := by
  have dial := d.sum_steps (fun i => z.pot δ (δ * d.tick i) (st.cut i))
  rw [st.first, st.last, d.tick_last, d.tick_first, mul_zero] at dial
  rw [← dial, mul_assoc, show d.N = G.res (hcard d.cells) by simp [Dial.N],
    ← sum_avg (fun i => z.Q (st.cut (d.right i)) - z.Q ⊤)]
  have := step.small_cells
  focus_sum
  intro i
  have best := st.best (d.right i)
  rw [d.tick_step, mul_add, mul_one] at best ⊢
  exact z.pot_step _ _ (st.best _) best (st.cheap step _) (st.cheap step _)
    (st.mono (by cash only [d.idx_step i]))

theorem total :
    z.chi ≤ₐ[z.b] δ * d.N * avg (fun i => z.Q (st.cut (d.right i)) - z.Q ⊤) := by
  have h := st.pot_total step
  simp only [pot, len_bot, Good.len z] at h
  trop only [h,z.F_top,z.F_bot,step.fine]


/-- Bill coverage. Use with `staircase`: it supplies such stairs exist.
For each price cell the right-hand cut is eligible for
`Best.det`, i.e., it is also a deterministic leakage optimizer.
-/
theorem bill :
    z.chi ≤ₐ[z.b] δ * d.N * avg (fun i => z.sale (st.cut (d.right i))) := by
  calc
    _ ≤ₐ[z.b] (1 + z.M / z.p) * z.chi := by
      rw [add_mul]
      trop only [z.chi_size]
    _ ≤ₐ[z.b] _ := by
      refine ((st.total step).mul_left_nonneg
        (show 0 ≤ 1 + z.M / z.p by trop) (by trop)).trans ?_
      rw [mul_left_comm]
      refine AlmostLE.mul_left_nonneg ?_ (mul_nonneg step.nn d.N_pos.le) step.cap
      focus_sum
      exact fun i => z.Q_sale (st.cheap step _)

end Stairs
end Mill
end OAI.NumberTheory.RankCircuits.MW

module

public import OAI.NumberTheory.Langlands.LMS.Stage.Slice.Reflect
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
public import OAI.NumberTheory.Langlands.EN.SplitDefs
import OAI.NumberTheory.Langlands.LMS.CenterGeo
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.LMS.Stage.Anchor.AnchorOps

/-!
# From reflection to absolute split optimality

Reflecting slice. Nearest product in ambient centered points:
for plot inputs, the output factors are plot states too.
Indeed they are in the slice by reflection and optimality/uniqueness;
and parallel by projection contraction, followed by product criterion.
Thus split in a plot is also optimal in ambient centered points.
Moreover optimal in any admissible extension, since a better competitor
would pull back.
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

variable [CenterAPI.{0}]

namespace Slice

/-- In the centered geometry, the full split of a point of the slice lies in
the slice. -/
private theorem Reflects.keep_split (h : R.Reflects) (p : RefSite V)
    (x : State ((S.sys p).centerGeo a.reg) (A.prod B))
    (hx : R.keep p ((S.sys p).unCenter a.reg x)) :
    R.keep p ((S.sys p).unCenter a.reg (split x).1) ∧
      R.keep p ((S.sys p).unCenter a.reg (split x).2) := by
  have cy := (S.sys p).centered_unCenter a.reg (split x).1
  have cz := (S.sys p).centered_unCenter a.reg (split x).2
  obtain ⟨u, v, hu, hv, he⟩ := h.self.split p hx cy cz
  have eq : EN.split x =
      ((S.sys p).asCenter a.reg u (R.centered hu),
        (S.sys p).asCenter a.reg v (R.centered hv)) := by
    apply split_eq_of_le
    rw [← (S.sys p).dist_unCenter a.reg x (splitProj x), splitProj, unCenter_tens]
    refine he.trans_le (le_of_eq ?_)
    have hm := (Jump.refl S).map_regMul p a.reg cy cz
    exact congrArg (dist _) hm.symm
  rw [eq]
  exact ⟨hu, hv⟩

end Slice

variable [JTheory.{0}]

private theorem parallel_split (p : RefSite V)
    (x : State ((S.sys p).centerGeo a.reg) (A.prod B))
    (hx : a.Parallel p ((S.sys p).unCenter a.reg x)) :
    a.Parallel p ((S.sys p).unCenter a.reg (split x).1) ∧
      a.Parallel p ((S.sys p).unCenter a.reg (split x).2) := by
  rw [← a.parallel_prod_iff, ← unCenter_tens]
  apply hx.of_dist
  intro t
  let y (A : Lab K) :=
    (S.sys p).asCenter a.reg (a.orbit p A t) (a.centered_orbit p A t)
  rw [a.orbit_prod]
  have h := dist_splitProj_le (y A ⊗ₑ y B) x
  rw [splitProj_tens] at h
  exact h

namespace Plot

variable (M : Plot R)

theorem split_abs (h : R.Reflects) (p : RefSite V)
    (x : State (M.W.geo p) (A.prod B))
    {y : S.sys p (a.reg.row A)} {z : S.sys p (a.reg.row B)}
    (hy : (S.sys p).Centered y) (hz : (S.sys p).Centered z) :
    dist x (splitProj x) ≤ dist (M.map p x) ((S.sys p).regMul a.reg y z) := by
  let w := (S.sys p).asCenter a.reg (M.map p x) (M.centered p x)
  obtain ⟨ku, kv⟩ := h.keep_split p w (M.keep p x)
  obtain ⟨pu, pv⟩ := parallel_split p w (M.parallel p x)
  obtain ⟨u, hu⟩ := (M.mem_range p).mpr ⟨ku, pu⟩
  obtain ⟨v, hv⟩ := (M.mem_range p).mpr ⟨kv, pv⟩
  apply (splitProj_min x u v).trans
  rw [← M.dist_map, M.map_tens, hu, hv]
  exact splitProj_min w
    ((S.sys p).asCenter a.reg y hy)
    ((S.sys p).asCenter a.reg z hz)

theorem split_jump (h : R.Reflects) (j : Jump S T) (hj : j.Admissible) (p : RefSite V)
    (x : State (M.W.geo p) (A.prod B))
    {y : T.sys p (j.reg.row (a.reg.row A))} {z : T.sys p (j.reg.row (a.reg.row B))}
    (hy : (T.sys p).Centered y) (hz : (T.sys p).Centered z) :
    dist x (splitProj x) ≤
      dist (j.map p (M.map p x)) ((T.sys p).regMul (a.reg.seq j.reg) y z) := by
  obtain ⟨u, v, hu, hv, he⟩ := (h j hj).split p (M.keep p x) hy hz
  rw [← he]
  exact M.split_abs h p x (R.centered hu) (R.centered hv)

end Plot
end OAI.NumberTheory.Langlands.LMS.Stage

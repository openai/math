module

public import OAI.NumberTheory.Langlands.LMS.Stage.Slice.Reflect
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
public import OAI.NumberTheory.Langlands.LMS.Stage.Ruler.Replicate
public import OAI.NumberTheory.Langlands.EN.StrongFlip
public import OAI.NumberTheory.Langlands.EN.GoodWorld
import OAI.NumberTheory.Langlands.LMS.Stage.Plot.Scatter
import OAI.NumberTheory.Langlands.LMS.Stage.ReflectProx
import OAI.NumberTheory.Langlands.LMS.Stage.ReflectSplit
import OAI.NumberTheory.Langlands.LMS.Stage.Minimizer
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.EN.World.SplitCost
import OAI.NumberTheory.Langlands.EN.SplitDiagonal

/-!
# Diagonal identities from reflection through duplication

We first obtain the strong quantitative swap bound directly via absolute
optimality of split, stability and wiring.

It remains to prove diagonal identities.
Through the duplication jump, we see any state on a **square label**
in the extension (`square`: unbundle and resize). On squared states
this is just the jump; product on grouped labels matches.
Absolute split optimality in the extension thus gives the diagonal
split identity. For proximal costs, the jump preserves optimizers;
also square preserves optimizers, by the ruler property and
absolute optimality in the original plot. Thus the diagonal
optimization identity.

These yield split properties by the EN diagonal lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n} {K : LabelKit}
  {A B : Lab K}
  {a : S.Anchor K} {R : Slice a}

namespace Plot

variable (M : Plot R)

theorem strongSwap [CenterAPI.{0}] [JTheory.{0}]
    (h : R.Reflects) (hs : S.Stable) (p) : StrongSwap (M.W.geo p) := by
  have sw : (S.sys p).Swap := by
    cases p with
    | gen => exact hs.gen
    | loc v => exact hs.loc v
  intro A B x
  obtain ⟨y, z, hy, hz, he⟩ := sw _ (M.centered_scatter p x)
  refine ⟨(split x).1, (split x).2, (M.split_abs h p x hy hz).trans ?_⟩
  rw [regMul, ← M.act_scatter, (S.sys p).cen.dist_act, ← M.dist_swap_scatter p x]
  exact he

section

variable {T : Stage C n} (q : S.Ruler halfScale T) (p : RefSite V)

private def square (x : State (M.W.geo p) (A.prod A)) :
    T.sys p (q.replicate.reg.row (a.reg.row A)) :=
  q.site p (M.scatter p x)

private theorem centered_square (x : State (M.W.geo p) (A.prod A)) :
    (T.sys p).Centered (M.square q p x) :=
  ((q.site p).centered_apply _).mpr (M.centered_scatter p x)

private theorem dist_square (x y : State (M.W.geo p) (A.prod A)) :
    dist (M.square q p x) (M.square q p y) = halfScale * dist x y := by
  rw [square, square, (q.site p).dist_eq, M.dist_scatter]

private theorem square_injective : Function.Injective (M.square q p (A := A)) := by
  intro x y he
  rw [← dist_eq_zero, M.dist_square, mul_eq_zero, or_iff_right halfScale_pos.ne',
    dist_eq_zero] at he
  exact he

private theorem square_tens (x : State (M.W.geo p) A) :
    M.square q p (x ⊗ₑ x) = q.replicate.map p (M.map p x) := by
  rw [square, M.scatter_tens]
  rfl

private theorem square_shuffle (y : State (M.W.geo p) (A.prod A))
    (z : State (M.W.geo p) (B.prod B)) :
    M.square q p (push (.shuffle A A B B) (y ⊗ₑ z)) =
      (T.sys p).regMul (a.reg.seq q.replicate.reg) (M.square q p y) (M.square q p z) := by
  rw [square, M.scatter_shuffle, (q.site p).map_act, (q.site p).map_act, (q.site p).map_mul,
    ← (T.sys p).act_trans]
  rfl

private theorem dist_double
    (x y : State (M.W.geo p) A) :
    halfScale * dist (x ⊗ₑ x) (y ⊗ₑ y) = dist x y := by
  apply (sq_eq_sq₀ (mul_nonneg halfScale_pos.le dist_nonneg) dist_nonneg).mp
  rw [mul_pow, halfScale_sq, dist_tens_sq]
  ring

variable [Rack.LimitAPI] [JTheory.{0}]

include q in
private theorem split_double [CenterAPI.{0}] (h : R.Reflects)
    (x : State (M.W.geo p) (A.prod B)) :
    split (push (.shuffle A B A B) (x ⊗ₑ x)) =
      ((split x).1 ⊗ₑ (split x).1, (split x).2 ⊗ₑ (split x).2) := by
  apply split_eq_of_min
  intro y z
  rw [← dist_push (Gate.shuffle A B A B).symm,
    ← dist_push (Gate.shuffle A B A B).symm _ (y ⊗ₑ z),
    push_symm_push, Gate.shuffle_symm, push_shuffle]
  apply (mul_le_mul_iff_right₀ halfScale_pos).mp
  rw [M.dist_double, ← M.dist_square q, M.square_shuffle, M.square_tens]
  exact M.split_jump h _ q.admissible_replicate p x
    (M.centered_square q p y) (M.centered_square q p z)

variable [HaveHeight.{0,0}] [WorldLaw M.W] {r : RefSpec V}

omit [Rack.LimitAPI] in
private theorem square_minimizer (h : R.Reflects)
    (hr : r.Valid M.W.wt) (z : M.W.Refs r (A.prod A)) :
    M.square q .gen (M.W.minimizer r z) =
      T.minimizer r (fun i => M.square q _ (z i)) := by
  have hr' : r.Valid n := M.wt ▸ hr
  rw [square, scatter, M.map_minimizer h hr, S.act_minimizer hr']
  exact q.gen_minimizer hr' _

include q in
private theorem minimizer_double (h : R.Reflects)
    (hr : r.Valid M.W.wt) (z : M.W.Refs r A) :
    M.W.minimizer r (fun i => z i ⊗ₑ z i) =
      M.W.minimizer r z ⊗ₑ M.W.minimizer r z := by
  have hr' : r.Valid n := M.wt ▸ hr
  apply M.square_injective q .gen
  rw [M.square_minimizer q h hr]
  simp_rw [M.square_tens, M.map_minimizer h hr]
  exact ((h _ q.admissible_replicate).map_minimizer hr' _
    (fun i => M.keep _ (z i))).symm

end

variable [CenterAPI.{0}] [JTheory.{0}] [HaveRuler.{0,0}] [Rack.LimitAPI]

theorem split_law (h : R.Reflects) (hs : S.Stable) (p) : EN.Split (M.W.geo p) := by
  obtain ⟨_, ⟨q⟩⟩ := HaveRuler.exists_ruler S halfScale halfScale_pos
  exact split_of_diagonal (StrongSwap.swapSplit (M.strongSwap h hs p))
    (fun x => M.split_double q p h x)

theorem splitCost [HaveHeight.{0,0}] [WorldLaw M.W]
    (h : R.Reflects) (hs : S.Stable) : SplitCost M.W := by
  obtain ⟨_, ⟨q⟩⟩ := HaveRuler.exists_ruler S halfScale halfScale_pos
  exact M.W.splitCost_of_diagonal (StrongSwap.swapSplit (M.strongSwap h hs .gen))
    (fun _ hr _ => M.minimizer_double q h hr)

end Plot
end OAI.NumberTheory.Langlands.LMS.Stage

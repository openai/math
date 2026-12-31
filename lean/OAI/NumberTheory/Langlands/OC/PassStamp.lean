module

public import OAI.NumberTheory.Langlands.OC.StageStamp
public import OAI.NumberTheory.Langlands.OC.Composite.CompositeRelay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-!
Ordinary windows through relay

On fixed-field window diagrams for the explicit composite realization,
assuming place windows pass like specialization, local ordinary
actions already available on the components (local matrices of
nonpositive limiting log size in every slice) pass too.
Window graph conventions use the image in the reduction of the
biproduct.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


variable {I : Type} {U : UFrame I} {s : I → Scale}
  {F : LField} (v : Place F)

namespace Space.Slice
variable {X Y : Space (Scale.sigma U s)} (x : X.Slice) (y : Y.Slice)
  (M : Mat X Y v.Comp)

abbrev compMatrix (i : I) : Mat (x.space i) (y.space i) v.Comp :=
  fun j => (M ⟨i,j⟩).submatrix (y.basis i j) (x.basis i j)

lemma assemble_atMost {c} (h : ∀ i, (compMatrix v x y M i).AtMost c) :
    M.AtMost c := by
  intro r hr
  change ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, ∀ b a, ‖M ⟨i,j⟩ b a‖ ≤ Real.exp (r * (s i).K j)
  filter_upwards [x.eventually,y.eventually] with i hx hy
  filter_upwards [hx, hy, h i r hr] with j k l hh b a
  obtain ⟨b,rfl⟩ := l.2 b
  obtain ⟨a,rfl⟩ := k.2 a
  exact hh _ _

lemma compMatrix_close {N : Mat X Y F} {c d : ℝ}
    (h : (M - N.atPlace v).AtMost c) (k : c < d) :
    ∀ᶠ i in U.f, (compMatrix v x y M i - (x.matrix y N i).atPlace v).AtMost d := by
  have e : ∀ᶠ i in U.f, ∀ᶠ j in (s i).U, ∀ b a,
      ‖(M - N.atPlace v) ⟨i,j⟩ b a‖ ≤ Real.exp (d * (s i).K j) := h d k
  filter_upwards [e] with i he r hr
  filter_upwards [he] with j he' b a
  exact (he' (y.basis i j b) (x.basis i j a)).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hr.le (by positivity)))

theorem compMatrix_approx [AdeleBoxBound] (g : X.grade = Y.grade)
    (h : ∀ i, (compMatrix v x y M i).AtMost 0) (d : ℝ) :
    ∃ (N : Mat X Y F) (n : ∀ i, Mat (x.space i) (y.space i) F), N.Admissible ∧
      (M - N.atPlace v).AtMost d ∧
      (∀ i, (n i).Admissible ∧ (compMatrix v x y M i - (n i).atPlace v).AtMost d) ∧
      ∀ᶠ i in U.f, x.matrix y N i = n i := by
  obtain ⟨c,k⟩ := exists_lt d
  obtain ⟨N,hN,e⟩ := Mat.fine_approx g (assemble_atMost v x y M h) c
  let P (i) (L : Mat (x.space i) (y.space i) F) :=
    L.Admissible ∧ (compMatrix v x y M i - L.atPlace v).AtMost d
  have each i : ∃ L, P i L ∧ (P i (x.matrix y N i) → x.matrix y N i = L) := by
    by_cases hh : P i (x.matrix y N i)
    · exact ⟨_, hh, fun _ => rfl⟩
    · obtain ⟨L,hL⟩ := Mat.fine_approx ((x.grade i).trans (g.trans (y.grade i).symm)) (h i) d
      exact ⟨L,hL,fun h => (hh h).elim⟩
  choose n good eq using each
  refine ⟨N,n,hN,e.mono k.le,good,?_⟩
  filter_upwards [x.admissible y hN,compMatrix_close v x y M e k] with i a b
  exact eq i ⟨a,b⟩

end Space.Slice

namespace Composite

variable {A : I → Base} {B : Base} (p : Base.Relay U A B)
  (r : ∀ i, Realization (s i) (A i))
  [Arith.PairTwistAPI]

local notation "tab" => tablet p.p (exhausts_full (fun i => Realization.full (r i)) U)
variable (X Y : Wire (Scale.sigma U s)) (M : Mat X.space Y.space v.Comp)
local notation "x" => tab X
local notation "y" => tab Y
local notation "Mi" => Space.Slice.compMatrix v (Tablet.slice x) (Tablet.slice y) M
local notation "R" => realization p r

theorem win_relay [AdeleBoxBound] [PathAPI] [WinAPI] (a b : ℝ)
    (g : X.space.grade = Y.space.grade) (h : ∀ i, (Mi i).AtMost 0)
    (z : ∀ i, Arith.Specialization ((A i).place F v))
    (w : Arith.Specialization (B.place F v))
    [∀ i, (z i).Good] [w.Good] (k : (p.place F v).Spec z w) :
    (p.place F v).win ((x).bridge.bip (y).bridge) a b (fun i =>
      winGraph _ _ _ _ _ ((r i).stageWin v a b ((x).stage i) ((y).stage i) (Mi i))) =
    winGraph _ _ _ _ _ ((R).win v a b X Y M) := by
  obtain ⟨N,n,hN,e,good,eq⟩ := Space.Slice.compMatrix_approx v _ _ M g h (-Arith.width a b)
  have passes : (x).bridge.GenMor (y).bridge
      (fun i => ((x).stage i).map ((y).stage i) (n i)) ((R).map X Y N) := by
    apply ((x).genMor y (exhausts_full (fun i => (r i).full) U) hN).congr
    filter_upwards [eq] with i hi
    exact congrArg _ hi
  have hm := Space.Slice.assemble_atMost v _ _ M h
  rw [← ((R).stamp X Y hm hN e).graph w]
  refine Eq.trans ?_ (k _ passes a b)
  refine congrArg _ (funext fun i => ?_)
  exact (((r i).stageStamp v _ _ _ _ (h i) (good i).1 (good i).2).graph (z i)).symm

end Composite
end OAI.NumberTheory.Langlands.OC

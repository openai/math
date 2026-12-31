module

public import OAI.NumberTheory.Langlands.LMS.Stage.Slice
public import OAI.NumberTheory.Langlands.LMS.Stage.ExtensionJump

/-!
# Reflection property of a slice

Persistent pullback conditions, on comparisons for split
and proximal optimizations. A slice reflects if such comparisons
pull back (even to points of the slice) from every admissible extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n} {K : LabelKit}
  {a : S.Anchor K}
  {D : Ac.{0}} [Tensor D] [Rows D] {T : Stage D n}

namespace Slice

structure Pulls (R : Slice a) (j : Jump S T) : Prop where
  split (p : RefSite V) {A B : Lab K}
      {x : S.sys p (a.reg.row (A.prod B))} (hx : R.keep p x)
      {y : T.sys p (j.reg.row (a.reg.row A))} {z : T.sys p (j.reg.row (a.reg.row B))}
      (hy : (T.sys p).Centered y) (hz : (T.sys p).Centered z) :
    ∃ (u : S.sys p (a.reg.row A)) (v : S.sys p (a.reg.row B)),
      R.keep p u ∧ R.keep p v ∧
        dist x ((S.sys p).regMul a.reg u v) =
          dist (j.map p x) ((T.sys p).regMul (a.reg.seq j.reg) y z)
  prox {A} (r : RefSpec V) (z : S.Refs r (a.reg.row A)) (hz : ∀ i, R.keep _ (z i))
      {x : T.G (j.reg.row (a.reg.row A))} (hx : T.G.Centered x) :
    ∃ y : S.G (a.reg.row A), R.keep .gen y ∧
      obj (S.cost r z) y ≤ obj (T.cost r (fun i => j.map _ (z i))) x

def Reflects (R : Slice a) : Prop :=
  ∀ {D : Ac.{0}} [Tensor D] [Rows D] {T : Stage D n} (j : Jump S T),
    j.Admissible → R.Pulls j

theorem Reflects.self {R : Slice a} (h : R.Reflects) : R.Pulls (.refl S) :=
  h _ (Jump.admissible_refl S)

end Slice
end OAI.NumberTheory.Langlands.LMS.Stage

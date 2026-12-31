module

public import OAI.NumberTheory.Langlands.LMS.Stage
public import OAI.NumberTheory.Langlands.RowCore
public import OAI.NumberTheory.Langlands.Groupoid

/-!
# Anchor lines in a stage

For Paper 7 Gaussian extension these yield a parallel subsystem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open Lab EN

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ}

/-- A register scheme with a generic anchor line of height zero.
Specializations are required to keep it a line. -/
structure Anchor (S : Stage C n) (K : LabelKit) where
  reg : SGFun K.groupoid (Row.core C)
  D (A : Lab K) : ℝ → S.G (reg.row A)
  zero (A) : D A 0 = 0
  centered (A) (t) : S.G.Centered (D A t)
  d (A) (t) : S.ht.d (D A t) = 0
  line (p) (A) (s t) :
    dist (S.sun p (D A s)) (S.sun p (D A t)) = |s - t| * dist (D A 1) 0
  act {A B : Lab K} (e : Gate A B) (t) :
    S.G.act (reg.iso e) (D A t) = D B t
  mul (A B : Lab K) (t) :
    D (A.prod B) t = S.G.act (reg.mulIso A B) (S.G.mul (D A t) (D B t))
  control {A B : Lab K} (e : Gate (A.prod B) (A.prod B))
      (he : ∀ a b, (e (a,b)).1 = a) (t) (ht : 0 ≤ t) :
    let x := S.G.act (reg.mulIso A B) (S.G.mul (D A t) 0)
    S.G.act (reg.iso e) x = x

namespace Anchor

variable {K : LabelKit} {S : Stage C n} (a : S.Anchor K)

def rate (A : Lab K) : ℝ := dist (a.D A 1) 0 ^ 2

def Parallel (p : RefSite V) {A : Lab K} (x : S.sys p (a.reg.row A)) : Prop :=
  S.J p (a.D A 1) x + S.J p (a.D A (-1)) x = 0

def lon (p : RefSite V) {A : Lab K} (x : S.sys p (a.reg.row A)) : ℝ :=
  S.J p (a.D A 1) x

end Anchor
end OAI.NumberTheory.Langlands.LMS.Stage

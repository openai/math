/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Stage.Convex
public import OAI.NumberTheory.RankCircuits.Flags.ViewMove
import OAI.NumberTheory.RankCircuits.Square.WC.Pole

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Stage

open NSA Growth HX HX.Obj Square
open scoped Square.CastFees Bounds

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {z : Station} (S : Stage z)

variable {S} {g : Scale} {i : S.V.Aut}

theorem Free.symm (p : S.Free g i) : S.Free g i.symm := by
  let a := S.k.body S.s 0
  have e : a.pole a i =ₐ[z.G.res z.h.v] a.pole a i.symm := by
    have := a.pole_inverse a i i.symm (by ext; simp) (by ext; simp)
    rtrop only [this]
  have m : S.D.mult ≼ₐ[z.G.res z.h.v] 1 := by rtrop
  refine ⟨p.1,?_⟩
  unfold a at e
  rtrop only [e.mul_left m,p.2,p.1]

namespace Lens
variable (h : S.Lens g)
variable {X Y : S.V.Flag}

theorem invariant (p : S.Free g i) (x : h.view.Pt) :
    h.loss (h.view.act i x) = h.loss x := by
  obtain ⟨X,f,rfl⟩ := h.view.exists_project x
  rw [Arena.Obj.act_eq,Arena.Obj.move_project]
  obtain ⟨b,n,m,c⟩ := f.bound
  have a := (h.shade (f.map i.cutMap)).le (h.shade f)
  refine le_antisymm (a.mpr (p.height c n m))
    (((h.shade f).le (h.shade (f.map i.cutMap))).mpr ?_)
  simpa using! p.symm.height (Flag.Within.move i c) n m

theorem d₁ (x : X.Fits g) (y : Y.Fits g) :
    Shade (X.d₁ Y / S.V.dim) ((h.view.project X x).d₁ (h.view.project Y y)) := by
  rw [Arena.Obj.d₁_project,S.dim,← h.unit]
  exact Shade.read h.below.le (h.view.small_d₁ x y)


theorem pair (x : X.Fits g) (y : Y.Fits g) :
    Shade (dot X Y) ((h.view.project X x).pair (h.view.project Y y)) := by
  rw [Arena.Obj.pair_project,dot,S.dim,← h.unit]
  exact Shade.read h.below.le (h.view.small_pair x y)

theorem dist (x : X.Fits g) (y : Y.Fits g) :
    Shade (sqDist X Y) ((h.view.project X x).d (h.view.project Y y) ^ 2) := by
  rw [Arena.Pt.d_sq,← Arena.Pt.pair_self,← Arena.Pt.pair_self]
  exact ((h.pair x x).add (h.pair y y)).sub ((Shade.two h.below.le).mul (h.pair x y))

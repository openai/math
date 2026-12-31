module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Horizontal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight

/-!
# Height spaces across levels

The full height space is the closure of the union of the height spaces
at Lie levels, which we define using closed span (directedness later).
This definition does not use families valued in the full horizontal
category. It embeds in that category's height space by level inclusions.

This file gives definitions of these spaces, the associated
representations as well as the data needed to assemble across levels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections ED WireSys

abbrev Base.heightScalar (B : Base) : Scalar B.R := B.scalar

namespace FundamentalCurve.Tower

variable [Division] {B : Base} [B.R.NeutralTensor]

namespace Level

variable {T : Tower B} {L M : T.Level}

/-- The height space at a level. Uses completed forms. -/
@[instance_reducible] def height : T.Level → Submodule ℂ B.heightScalar.H
  | .lie q => (T.motion q).height B.heightScalar true
  | .full => (⨆ q, (T.motion q).height B.heightScalar true).topologicalClosure

theorem isClosed_height (L : T.Level) : IsClosed (L.height : Set B.heightScalar.H) := by
  cases L with
  | lie q => exact WireSys.Sub.isClosed_height ..
  | full => exact Submodule.isClosed_topologicalClosure _

instance (L : T.Level) : CompleteSpace L.height := L.isClosed_height.completeSpace_coe

/-- Specification at full level by comparison to Lie levels. -/
def FullAction (a : UAct T.Z (height (full : T.Level))) : Prop :=
  ∀ (q : LieQuotient T.K) (z : T.Z) (v : (T.motion q).height B.heightScalar true) w,
    (v : B.heightScalar.H) = (w : height (full : T.Level)).val →
    (a.ρ z w).val = (((T.motion q).heightRep B.heightScalar true).ρ (TimeGroup.map q.proj z) v).val

@[instance_reducible] def heightAct : (L : T.Level) → UAct L.Z L.height
  | .lie q => (T.motion q).D.heightAct B.heightScalar true
  | .full => UAct.pick FullAction

/-- The height representation (inverse of the right action). -/
abbrev heightRep (L : T.Level) : HilbRep L.Z := L.heightAct.rep

theorem unitary_heightRep (L : T.Level) : L.heightRep.Unitary := L.heightAct.unitary

end Level

variable (T : Tower B)

/-- Full height space. -/
abbrev height := (Level.full : T.Level).height

/-- Full height representation. -/
abbrev heightRep : HilbRep T.Z := (Level.full : T.Level).heightRep

theorem unitary_heightRep : T.heightRep.Unitary := Level.unitary_heightRep _

/-- Assembly data for comparison across levels. -/
structure CoherentHeight : Prop where
  mono : Monotone (Level.height (T := T))
  intertwine {L M : T.Level} (h : L ≤ M) (z : M.Z) (v : L.height) (w : M.height) :
    v.val = w.val →
    (M.heightRep.ρ z w).val = (L.heightRep.ρ (TimeGroup.map (Level.projOfLE h) z) v).val
  dense : Dense { v : T.height | ∃ q : LieQuotient T.K, v.val ∈ (Level.lie q).height }

end FundamentalCurve.Tower
end OAI.NumberTheory.Langlands

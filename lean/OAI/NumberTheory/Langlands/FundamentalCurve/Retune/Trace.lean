module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.Ready
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.TraceLaw

/-! Trace comparison. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune

open Analysis.Langlands
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

open HeckeLFunctions Lift
attribute [local instance low] InnerProductSpace.complexToReal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {P : Type} [AddCommGroup P] [Module ℝ P]
lemma trace_tick (neg : Bool) (Q : QuatStr V) (x) :
    PSquare.trace (tick neg Q x) = PSquare.trace x :=
  PSquare.trace_map_of_isometry (swing neg Q) (rotate neg Q).isometry x

lemma injective_tick (neg : Bool) (Q : QuatStr V) :
    Function.Injective (tick neg Q) :=
  (PSquare.isometry_map (f := swing neg Q) (rotate neg Q).isometry).injective



namespace Tune
variable [Points k] [Points l] [HaveOmega k] [HaveOmega l]
  {e : Retag k l} {neg : Bool} (t : Tune e neg)
  {D : Display l} [IsSite D] {U : Setup D P}
  (Q : QuatStr V) (b : U.Leaf V)
variable [Lattice P]

lemma trace (hp : U.family.HasPatterns (b.forms.restrictScalars ℝ))
    {deg} (h : b.TraceLaw deg) : (t.sound.read Q b).TraceLaw deg where
  injective := by
    intro x x' p
    refine injective_tick neg Q (h.injective (Γₘ.ext fun Y => ?_))
    obtain ⟨X,rfl⟩ := (e.visit_reindex D).obj.2 Y
    rw [← t.left_read Q b X hp, ← t.left_read Q b X hp, p]
  attain {x p} hx := h.attain ((trace_tick neg Q x).trans hx)
  necessary := by
    rintro x p y
    obtain ⟨z,rfl⟩ := (dDown e U.family).surjective y
    intro hy
    exact (trace_tick neg Q x).symm.trans (h.necessary (t := tick neg Q x) (p := p) (d := z)
      ((t.global_read Q b hp (x,p) z).mp hy))

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune

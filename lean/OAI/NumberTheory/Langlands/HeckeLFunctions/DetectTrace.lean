module

public import Mathlib.Analysis.InnerProductSpace.PiL2

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.TraceLaw
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.DetectorAPI
public import OAI.NumberTheory.Langlands.HeckeLFunctions.WeightBasic
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.Match
import OAI.NumberTheory.Langlands.HeckeLFunctions.Legs.Single

/-! The detector and unary attainments give the exact trace law. -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Analysis.Langlands

attribute [local instance low] InnerProductSpace.complexToReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

public theorem wtT_trace (Q : QuatStr E) (t : Tens 1 E) :
    (wtT Q t).1 0 = PSquare.trace t := by
  have eq : PSquare.lift (innerSL ℝ) = PSquare.trace (E := E) := by
    refine PSquare.ext_sq fun x => ?_
    change PSquare.lift (innerSL ℝ) (PSquare.mul ℝ x x) = PSquare.trace (PSquare.mul ℝ x x)
    rw [PSquare.lift_mul, PSquare.trace_mul]
    · rfl
    · exact fun a b => real_inner_comm b a
  rw [wtT_fst, eq]
  exact PSquare.trace_map_of_isometry (Legs.proj ℝ 0) (Legs.once ℝ).symm.isometry t

namespace Lift.Setup.Leaf

open FundamentalCurve Sites Forms

variable {k : Type} [Field k] [Points k]
  {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
  {U : Setup D P} {X : D.Test}
  [Nontrivial E] {Q : QuatStr E}
  {l : U.Leaf (Legs 1 E)} {deg : P →ₗ[ℝ] ℝ}

/-- Unary detector criterion. For one leg, we go between its two instances
of real IPS (via `complexToReal`, or via `PiLp`); in this application
Lean can even unify the traces definitionally. -/
public theorem Ready.traceLaw (r : l.Ready X) (red : U.ext.Chart U.star X)
    (det : U.Detective X (l.forms.restrictScalars ℝ) (wtT Q))
    (attain : ∀ (t : Tens 1 E) p, PSquare.trace t = deg p → (t,p) ∈ l.domain) :
    l.TraceLaw deg := by
  refine ⟨det.patterns,fun {t p} => attain t p,?_⟩
  obtain ⟨x,hx⟩ := exists_norm_eq (Legs 1 E) zero_le_one
  let g : P →ₗ[ℝ] Tens 1 E := deg.smulRight (PSquare.sq ℝ x)
  let w := (wtT Q).toLinearMap.comp g
  have eqn (t p) (h : wtT Q t = w p) : PSquare.trace t = deg p := by
    rw [← wtT_trace Q, h]
    change (wtT Q (deg p • PSquare.sq ℝ x)).1 0 = _
    rw [wtT_trace, map_smul, PSquare.trace_sq, hx, one_pow, smul_eq_mul, mul_one]
  have tune : Tunable (wtT Q) w := by
    intro p
    refine ⟨0,le_rfl,fun _ => p,?_,fun _ => ⟨g p,rfl⟩,tendsto_const_nhds⟩
    intro i
    rw [sub_self, abs, neg_zero, sup_idem, smul_zero]
  have law := r.match_weights red det tune fun t p h => attain t p (eqn _ _ h)
  intro t p d h
  exact eqn t p ((law.global t p).mp ⟨d,h⟩)

end Lift.Setup.Leaf
end OAI.NumberTheory.Langlands.HeckeLFunctions

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Mosaic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaintCost
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Loss
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.ScopeGraph
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Wire dictionary between a mosaic and an active category

Every full-level active category sees all wires, cuts, arrows of a
mosaic, preserving the fee in that axis.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {n : ℕ} {i : Fin n} (M : Mosaic T n) {S : T.Screen i} (h : S.Full)
  {X Y : B.R.N}

/-- Evaluation as a paint: in particular `eval` is a tensor functor,
`map` and `scalar` give preservation of wire maps and scalars,
and `rank` gives agreement on image ranks. -/
abbrev exhibit (h : S.Full) : M.S.Paint S.R where
  F := S.F
  emb := (S.emb.inv h).comp M.out

namespace exhibit

theorem read (p : M.S.Cut X) :
    S.see ((exhibit M h).chip p) = M.out p := S.emb.app_inv h _

theorem graph (f : M.S.A X Y) :
    S.see (S.F.genGraph ((exhibit M h).arr f)) = M.graph f := by
  rw [← (exhibit M h).graph, read]

theorem bijective : Function.Bijective ((exhibit M h).arr (X := X) (Y := Y)) := by
  let g := (exhibit M h).shift
  let S' := (exhibit M h).scope
  let f : S'.Shift M.S := ⟨M.incl.comp S.emb⟩
  refine ⟨fun _ _ => g.arr_inj.mp, fun φ => ⟨f.arr φ, ?_⟩⟩
  apply (S'.graph_inj (f := g.arr (f.arr φ))).mp
  erw [← g.graph, ← f.graph]
  apply S.see_injective
  exact (read M h _).trans (M.round _)

theorem agree (s : S.Degree) : (exhibit M h).Match (M.beam i) := by
  intro X Y f
  unfold Scope.Paint.cost Scope.Paint.hue
  rw [s _, read]

variable [T.ProductLaws] (s : S.Degree)
include s

theorem gray : (exhibit M h).Gray := by
  intro X
  apply EReal.coe_eq_coe_iff.mp
  change ((S.bundle X).deg : EReal) = _
  rw [← Bundle.d_top, s, Screen.see, S.emb.app_top, EReal.coe_zero, ProductLaws.d_eq_zero]
  exact (T.const i).top

theorem cost (f : M.S.A X Y) :
    (M.beam i).cost f =
      (S.bundle X).form.pole (S.bundle Y).form ((exhibit M h).arr f) :=
  (agree M h s f).trans ((gray M h s).pole f).symm

theorem rat (f : M.S.A X Y) :
    (M.beam i).rat f ↔ (S.bundle X).Rat (S.bundle Y) ((exhibit M h).arr f) := by
  rw [Scope.Beam.rat, cost M h s, ← Bundle.pole_lt_top, lt_top_iff_ne_top]

theorem height {f : M.S.A X Y} (hf : (M.beam i).rat f) :
    (M.beam i).height f = S.R.deg (loss (S.bundle X) (S.bundle Y) ((exhibit M h).arr f)) := by
  rw [Scope.Beam.height, cost M h s, pole_eq ((rat M h s _).mp hf)]

end exhibit
end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

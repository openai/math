module

public import OAI.NumberTheory.Langlands.ComparisonAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.ArithmeticTheorem.Arithmetic
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic

/-!
# Proof of arithmetic criterion from both arithmetic inputs
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Exact

open FRep

open Hodge.Weighted

variable [PeriodRings] [GeoAPI] [ArithmeticTheorem]

private lemma geometric {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    (h : X.TraceOK) (x : X.Arithmetic ι) : X.Geometric := by
  obtain ⟨d, _, _, hd⟩ := x
  simpa using (ArithmeticTheorem.arithmetic (h.tate d) hd).1.tate (-d)

theorem criterion [g : GeometricArithmetic] : ArithmeticCriterion where
  toGeometricArithmetic := g
  geometric := geometric
  equiv h _ := ⟨fun x => GeometricArithmetic.arithmetic x h.semisimple _, geometric h⟩
  transfer hx sx y t :=
    geometric y ((GeometricArithmetic.arithmetic hx sx _).transfer t)

end OAI.NumberTheory.Langlands.WeightMonodromy.Exact

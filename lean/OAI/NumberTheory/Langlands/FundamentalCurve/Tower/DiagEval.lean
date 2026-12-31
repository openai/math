module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Address
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal

/-!
# Diagonal lengths — chart readings

Length laws at evaluations, with addresses. The assertion at one
evaluation is `d.EvalLaws ζ`. It includes agreement on trial values.

Also a formula for the `trace` of a two-cut quotient, and its initial slope.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith

variable [RankQuotients.{0}]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J]

/-- Reading in a realization at one evaluation. -/
@[instance_reducible]
def Realization.evalRead (e : T.Realization J) {v : e.R.Place}
    (ζ : v.Eval) (s : ℝ) : WinRead (T.prod J) :=
  WinRead.chamber ζ v.canSpec (F := e.F) e.emb s

namespace Active.Diagonal

variable {y : J} {e : T.Active y} (d : e.Diagonal)
variable {i : J} {hi : i ≠ y} {U : Profile.Cell T.K} {hU : 0 < U.size}

abbrev addr := (d.lines i hi).addr (hU := hU)

structure EvalLaws (ζ : (d.box i hi U hU).Eval) : Prop where
  same (s) : (e.evalRead ζ s).Same (T.diagRead y i (d.addr ζ) s)
  tangent : WinRead.Tangent (e.evalRead ζ) (T.const y) (T.residue y i (d.addr ζ))
  trace {X} {x x' : (T.prod J).pred X}
      (hx : (e.model.bundle X).Rational (e.cut x))
      (hx' : (e.model.bundle X).Rational (e.cut x')) (s) :
    ζ.trace ((e.model.bundle X).sat (e.cut x) ⊔ (e.model.bundle X).sat (e.cut x')).quot s =
      let p := T.diagRead y i (d.addr ζ) s
      max s 0 * (T.prod J).mass X - rk (p.sp x ⊔ p.sp x')
  slope {X} {x x' : (T.prod J).pred X}
      (hx : (e.model.bundle X).Rational (e.cut x))
      (hx' : (e.model.bundle X).Rational (e.cut x')) :
    ζ.slope ((e.model.bundle X).sat (e.cut x) ⊔ (e.model.bundle X).sat (e.cut x')).quot 0 =
      (T.prod J).mass X -
        rk (T.residue y i (d.addr ζ) x ⊔ T.residue y i (d.addr ζ) x')

end Active.Diagonal
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

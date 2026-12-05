module
public import Mathlib.Analysis.Complex.Circle
public import OAI.Yamabe.Monopole.GaugeAxis

namespace OAI

/-!
# Matter and Lie indices, diagonal torus weights

The lifted gauge group is SU(2)^3 × Circle. Its diagonal subgroup is four circles
`DiagonalTorus`. Angles in turns. Lie algebra axes Z,X,Y in that order.
-/

@[expose] public section
namespace Yamabe.Monopole

/-- Coordinates of trilinear and charged pieces. -/
abbrev Weight := (Fin 2 × Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 3 × Fin 2)

/-- Angles for the three simple-group tori and abelian circle, in turns. -/
abbrev TorusAngles := Fin 4 → ℝ

/-- Diagonal torus. -/
abbrev DiagonalTorus := Fin 4 → Circle

/-- Exponentiate turns. -/
noncomputable def TorusAngles.diag (t : TorusAngles) : DiagonalTorus := fun i => Real.fourierChar (t i)

/-- Opposite weight index. -/
def Weight.flip : Weight → Weight
 | .inl (a,b,c) => .inl (a.rev,b.rev,c.rev)
 | .inr (a,b,d) => .inr (a.rev,b.rev,d.rev)

/-- Opposite root index. -/
def Axis.flip : Axis → Axis
 | .inl (i,h) => .inl (i,-h)
 | .inr u => .inr u

/-- Weight vector. -/
def Weight.coeff : Weight → Fin 4 → ℤ
 | .inl (a,b,c) => ![![1,-1] a, ![1,-1] b, ![1,-1] c, 0]
 | .inr (a,b,d) => ![![1,-1] a, ![2,0,-2] b, 0, ![1,-1] d]

/-- Root-weight vector. -/
def Axis.coeff : Axis → Fin 4 → ℤ
 | .inl (i,h) => fun j => if j = i.castSucc then ![0,2,-2] h else 0
 | .inr _ => 0

noncomputable section

/-- Evaluate an integer tuple on angles. -/
def TorusAngles.pairing (w : Fin 4 → ℤ) : TorusAngles →L[ℝ] ℝ :=
  ∑ i, (w i : ℝ) • ContinuousLinearMap.proj i

/-- Evaluate an integer tuple on circles. -/
def DiagonalTorus.pairing (w : Fin 4 → ℤ) : DiagonalTorus →* Circle :=
  ∏ i, (Pi.evalMonoidHom _ i)^w i

/-- Evaluation of weight on angles. -/
def Weight.eval (w : Weight) : TorusAngles →L[ℝ] ℝ := TorusAngles.pairing w.coeff

/-- Evaluation of root-weight on angles. -/
def Axis.eval (w : Axis) : TorusAngles →L[ℝ] ℝ := TorusAngles.pairing w.coeff

/-- Evaluation of weight on circles. -/
def Weight.char (w : Weight) : DiagonalTorus →* Circle := DiagonalTorus.pairing w.coeff

/-- Evaluation of root-weight on circles. -/
def Axis.char (w : Axis) : DiagonalTorus →* Circle := DiagonalTorus.pairing w.coeff

end
end Yamabe.Monopole

end

end OAI

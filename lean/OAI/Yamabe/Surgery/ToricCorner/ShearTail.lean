module

public import OAI.Yamabe.Surgery.ToricCorner.ShearStatic
public import OAI.Yamabe.Surgery.ToricCorner.FormsBasic
public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalStretch
public import OAI.Yamabe.Surgery.ToricCorner.Labels
public import OAI.Yamabe.Surgery.ToricCorner.Pitch

namespace OAI

/-!
Geometry near one ray of a developed corner. From the ray towards infinity
one momentum `p 0` is the pin-normal coordinate; the other `p 1` is
transverse and positive. `tail` is pin times transverse cusp, up to:
* The developed lattice shear, merited only on the source side; when the
  normal momentum is large compared to pin width, one can and should
  undo that shear. The transition is modeled on a Hessian potential going
  into the corner, and on the seam collar formula coming out. `corr` is
  one on the Hessian end and zero on the seam end.
* The allowed stretch of the transverse metric, to reduce the mixed
  torsion wherever pin width has to change rapidly.

We keep the strip in which the amount of shear varies disjoint from the
support of the stretch, making both estimates simpler.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Yamabe.Surgery.ToricCorner

/-- Argument of the width schedule.
Chosen to match exactly across the middle of a pin. -/
def Seam.ax (a : Seam) (p : Vec) : ℝ := p 1 + a.amt * p 0

/-- Toric field at a point on the end of the fan described by a ray.

Let `x` be pin-normal, `y` transverse. `q` below is the displaced
transverse coordinate obtained by a truncated shear. Hold `s` (pin
scale) constant when computing the slope and acceleration of this
displacement. In the frozen model, use

`H(x,y)=F(s,x)-1-log q`

as symplectic potential. Thus transversally we have the cusp potential,
displaced. Put `U=H''` and `v=p dH-H`. Actual `s` varies and there are
two modifications:
* the terms marked `corr` are cut off away from the corner;
* the transverse line element `dq/q` can be stretched by `√k`.
-/
def tail (a : Seam) (s corr k : ℝ) (p : Vec) : MetricCoefficients :=
  let x := p 0
  let y := p 1
  let q := y + a.amt * shearShift s x
  let m := a.amt * deriv wave (x / s)
  let acc := a.amt * deriv (deriv wave) (x / s) / s
  let u := k / q ^ 2
  MetricCoefficients.pack !![ExceptionalProfile.U s x - corr * (acc / q) + m^2*u, m*u; m*u, u]
    (ExceptionalProfile.V s x + Real.log q - corr * ((x*m + y - q)/q))

/-- Full ray model with varying pitch `w`. `r` sets an interpolation threshold
away from a central corner. Set `r = 0` for use with constant pitch. -/
def rayField (a : Seam) (w : ℝ → ℝ) (r : ℝ) (p : Vec) : MetricCoefficients :=
  let s := w (a.ax p)
  tail a s (Real.smoothTransition (2 - r * p 1))
    (ExceptionalProfile.stretchFactor s (speed w (a.ax p)) (p 0)) p

end Yamabe.Surgery.ToricCorner

end

end

end OAI

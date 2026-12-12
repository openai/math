module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MeasurementLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SpeedTests

/-!
# Symmetric contribution to first variation

Companion to `FirstVariation`. For the contrast X − Y,
even its symmetric part alone gives the entire first variation;
more precisely, a squared distance derivative along the commutator below.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open NormedSpace SurfaceEnergy
open scoped Matrix.Norms.Frobenius

def hermPart (z : ℂ) : Two := (1/2 : ℝ) • (l 1 0 z + star (l 1 0 z))

def skewPart (z : ℂ) : Two := l 1 0 z - hermPart z

def torque : Two :=
  let f z := skewPart z * hermPart z - hermPart z * skewPart z
  f 1 + f Complex.I

variable [Digit] {A : Arena} {t : Therm}

local notation "N" => ComplexState A t Unit

def symmetric (a b : N) (α γ : ℝ) :=
  ((streak (pair a b) (l α γ 1)).toReal ^ 2 +
    (streak (pair a b) (l α γ Complex.I)).toReal ^ 2) / 2

def bare (a b : N) := symmetric a b 1 0 - symmetric a b 0 1

def alternatingPart (P : PairGauge) (a b : N) (α γ : ℝ) :=
  P.M a b α γ - symmetric a b α γ

def altContrast (P : PairGauge) (a b : N) :=
  alternatingPart P a b 1 0 - alternatingPart P a b 0 1

structure FirstVariationEstimates (P : PairGauge) : Prop where
  finite {a b : N} (h : Edge a b) (v : Two) : streak (pair a b) v ≠ ⊤
  readings {a b : N} (h : Edge a b) {B D} (hB : Appraisal B)
      (f : Formula general glCoord (pair a b) B D) (α γ : ℝ) :
    (∀ v, D.p v v = (streak (pair a b) v).toReal ^ 2) ∧
    alternatingPart P a b α γ = D.b (l α γ 1) (l α γ Complex.I)
  separated {a b : N} (h : Edge a b) {B D} (hB : Appraisal B)
      (f : Formula general glCoord (pair a b) B D) :
    D.p (hermPart 1) (skewPart 1) = bare a b / 4 ∧
    D.p (hermPart Complex.I) (skewPart Complex.I) = bare a b / 4 ∧
    D.b (hermPart 1) (skewPart Complex.I) = altContrast P a b / 4 ∧
    D.b (skewPart 1) (hermPart Complex.I) = altContrast P a b / 4
  vanish {a : N} (h : Edge a a) : bare a a = 0 ∧ altContrast P a a = 0
  action (a b : N) (u : ℝ) :
    (pair a b).wire (exp (u • torque)) = pair (a.dial (-u)) (b.dial u)
  variation {a b w : N} (s : ℝ) (h : Edge a b) (h' : Edge (w.dial s) (w.dial s))
      (da db : ℝ)
      (ha : HasDerivAt (fun r => dist (w.dial r) a ^ 2) da s)
      (hb : HasDerivAt (fun r => dist (w.dial r) b ^ 2) db s) :
    let c := w.dial s
    HasDerivAt (fun u => dist ((pair c c).wire (exp (u • torque))) (pair a b) ^ 2)
      (-(da - db)) (0 : ℝ) ∧
    (∀ r, Edge (walk c a r) (walk c b r)) ∧
    HasDerivWithinAt (fun r => bare (walk c a r) (walk c b r)) (-(da - db)) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (fun r => altContrast P (walk c a r) (walk c b r)) 0 (Set.Ici 0) 0

class Torque : Prop where
  matrix : torque = signature
  single (z : ℂ) (hz : z = 1 ∨ z = Complex.I) :
    let b := (2:ℝ) • skewPart z
    torque = b * hermPart z - hermPart z * b
  atA [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {P : PairGauge}
    (hP : Matches P) : FirstVariationEstimates (A := A) (t := t) P

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec

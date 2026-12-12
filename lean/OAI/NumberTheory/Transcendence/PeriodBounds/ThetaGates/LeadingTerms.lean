module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ThetaMatrix

/-!
# Leading terms for each column and the determinant

Further formulas in proof of *Arithmetic estimates* F.17. We specify minimization
_before_ summing, as well as the analytic coefficient (asymptotic
coefficient for general plane labels).
-/

@[expose] public section
noncomputable section

open Set Filter UpperHalfPlane
open scoped Topology

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

/-- Data for lowest terms, in the normalization S or R from the paper.
The eta unit is left aside. -/
structure FaceTerms where
  degree : ℤ → ℝ
  coeff : ℤ → ℂ
  low : ℝ

def FaceTerms.tie (a : FaceTerms) (n : ℤ) : ℂ :=
  if a.degree n = a.low then a.coeff n else 0

def FaceTerms.initial (a : FaceTerms) : ℂ := ∑' n, a.tie n

def FaceTerms.series (a : FaceTerms) (τ : ℍ) (n : ℤ) : ℂ :=
  a.coeff n * e (a.degree n * τ)

/-- S-series. -/
def oddFace (v : Plane ℝ) : FaceTerms where
  degree n := (v true + 1/2 + n)^2/2 - 1/24
  coeff n := e ((n+1/2) * (v false + 1/2) + v true * v false / 2)
  low := siegelOrder v

/-- R-series. -/
def columnLeadingTerms (v : Plane ℝ) (j : Bool) : FaceTerms where
  degree n := (v true + j.toNat/2 + n)^2 - 1/24
  coeff n := e ((2*n + j.toNat) * v false + v true * v false)
  low := integerDistance (v true + j.toNat/2)^2 - 1/24

def etaUnit (τ : ℍ) : ℂ := ModularForm.eta τ * e (-(τ:ℂ)/24)

/-- Asymptotic coefficient. -/
def InitialAt (f : ℍ → ℂ) (r : ℝ) (c : ℂ) :=
  Tendsto (fun τ => f τ * e (-(r:ℂ)*τ)) atImInfty (𝓝 c)

structure FaceTerms.Good (a : FaceTerms) (f : ℍ → ℂ) : Prop where
  series (τ) : HasSum (a.series τ) (f τ * etaUnit τ)
  coeff (n) : a.coeff n ≠ 0
  low : IsLeast (range a.degree) a.low
  two {n m k} (ne : n ≠ m)
      (en : a.degree n = a.low) (em : a.degree m = a.low)
      (ek : a.degree k = a.low) : k = n ∨ k = m
  tie : Summable a.tie
  lead : InitialAt f a.low a.initial

abbrev ThetaPairIndex := Bool × ℤ × ℤ

def halfForward (i : ThetaPairIndex) : ℤ × ℤ :=
  let n := 2*i.2.1 + i.1.toNat
  let m := 2*i.2.2 + (!i.1).toNat
  ((n + m - 1) / 2, (n - m - 1) / 2)

def rowFace (v w : Plane ℝ) (σ j : Bool) : FaceTerms := columnLeadingTerms (v + sign σ • w) j

/-- Determinant terms, for the R numerator (bracket phases cancel). -/
def crossDegree (v w : Plane ℝ) (i : ThetaPairIndex) : ℝ :=
  (rowFace v w false i.1).degree i.2.1 + (rowFace v w true (!i.1)).degree i.2.2

def crossCoeff (v w : Plane ℝ) (i : ThetaPairIndex) : ℂ :=
  sign i.1 * ((rowFace v w false i.1).coeff i.2.1 * (rowFace v w true (!i.1)).coeff i.2.2)

def doubleFace (v : Plane ℝ) := oddFace ((2:ℝ) • v)

def Whole (d : ℕ) (x : ℝ) := ∃ j : ℤ, d*x = j

def FaceTerms.Whole (a : FaceTerms) (d : ℕ) := ∀ i, ThetaGates.Whole d (a.degree i)

structure Level.Columns (l : Level) (b : Frame) (w : l.Half) (f : l.F) (p : l.A) : Prop where
  clear :
    let v := l.coord b f
    let z := w.val p
    (oddFace v).Whole l.den ∧ (doubleFace v).Whole l.den ∧ (doubleFace z).Whole l.den ∧
    ∀ σ j, (rowFace v z σ j).Whole l.den

  opposite :
    let v := l.coord b f
    let r j := l.order b w f p j
    let x σ j := (rowFace v (w.val p) σ j).low - 2 * (oddFace v).low
    (∀ σ j, r j ≤ x σ j) ∧
    ∃ j, x false j = r j ∧ x true (!j) = r (!j)

  determinant :
    let v := l.coord b f
    let z := w.val p
    let r := l.order b w f p false + l.order b w f p true
    let a := doubleFace v
    let c := doubleFace z
    let den := oddFace v
    r = a.low + c.low - 4*den.low ∧
    IsLeast (range (crossDegree v z)) (r + 4*den.low) ∧
    (∀ τ : ℍ, HasSum (fun i => crossCoeff v z i * e (crossDegree v z i * τ))
      ((l.block w τ v p).det * oddNorm τ v ^ 4 * etaUnit τ ^ 2)) ∧
    HasSum (fun i => if crossDegree v z i = r + 4*den.low then crossCoeff v z i else 0)
      (a.initial * c.initial) ∧
    a.initial ≠ 0 ∧ c.initial ≠ 0 ∧ den.initial ≠ 0 ∧
    InitialAt (fun τ => (l.block w τ v p).det) r (a.initial * c.initial / den.initial ^ 4)

structure ColumnFace : Prop where
  flip (x) : integerDistance (x+1/2) = 1/2 - integerDistance x

  eta : Tendsto etaUnit atImInfty (𝓝 1)
  low (v) : (oddFace v).low = integerDistance (v true + 1/2)^2/2 - 1/24
  odd (v) : (oddFace v).Good (fun τ => oddNorm τ v)
  even (v j) : (columnLeadingTerms v j).Good (fun τ => evenNorm τ v j)
  no_cancel {v} (hv : v ∉ range inc) : (oddFace v).initial ≠ 0

  odd_term (τ v n) : (oddFace v).series τ n =
    e (v true * Z τ v / 2 - τ/24) * thetaTerm τ (Z τ v) n
  even_term (τ v j n) : (columnLeadingTerms v j).series τ n =
    e (v true * Z τ v - τ/24) * evenTerm τ (Z τ v) j n

  cancel (v w : Plane ℝ) :
    e (bracket v (sign false • w)) * e (bracket v (sign true • w)) = 1
  bij : Function.Bijective halfForward
  transport (v w i) :
    let a := doubleFace v
    let b := doubleFace w
    let s := (halfForward i).1
    let t := (halfForward i).2
    crossDegree v w i = a.degree s + b.degree t ∧
    crossCoeff v w i = a.coeff s * b.coeff t

  columns (l : Level) (b w f) {p : l.A} (hp : p ≠ 0) : l.Columns b w f p

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ThetaMatrix

/-!
# Generators of coordinate changes

Companion to `Gates`; further specification of the bit matrices and
multipliers in the theta gate statements.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix MatrixGroups UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open ModularGroup (S T)
open ModularForm (eta)
open Complex (I)

/-- Words in the binary Fourier, quarterPhase, Pauli and their adjoints. -/
inductive GeneratedThetaAction : Mat Bool → Prop
  | bin : GeneratedThetaAction binary
  | quarterPhase : GeneratedThetaAction quarterPhase
  | drum {A} (h : A ∈ pauli) : GeneratedThetaAction A
  | one : GeneratedThetaAction 1
  | mul {A B} (a : GeneratedThetaAction A) (b : GeneratedThetaAction B) : GeneratedThetaAction (A * B)
  | adj {A} (a : GeneratedThetaAction A) : GeneratedThetaAction Aᴴ

def FinitePhaseMatrix (d : ℕ) (A : Mat Bool) : Prop :=
  ∃ (z : ℂ) (B : Mat Bool), z ^ d = 1 ∧ GeneratedThetaAction B ∧ A = z • B

/-- The phased/permuted matrix of a half-shift h. -/
def PauliShift (h : Plane ℝ) (P : Mat Bool) : Prop :=
  P ∈ pauli ∧
  ∀ j : Bool, ∃ k : Bool, (∃ n : ℤ, (j.toNat:ℝ) + 2*h true = k.toNat + 2*n) ∧
    ∀ i, P i j = if i = k then e (j.toNat*h false + h false*h true : ℝ) else 0

structure CoordinateActionLaws : Prop where
  finite_group (l : Level) {A} (h : FinitePhaseMatrix l.den A) : A ∈ turns l.den
  turn (l : Level) (b b' w γ) (h : refract γ b = b') :
    ∃ T : l.Turn b b' w γ, ∀ p, FinitePhaseMatrix l.den (T.bit p)

  half (l : Level) (w w' : l.Half) {p} (hp : p ≠ 0) :
    let h := w'.val p - w.val p
    let z := e (bracket h (w.val p))
    z ^ l.den = 1 ∧
      ∃ P, PauliShift h P ∧ FinitePhaseMatrix l.den (z • P) ∧
      ∀ τ v, l.block w' τ v p = l.block w τ v p * (z • P)

  inversion (τ : ℍ) :
    ((S • τ : ℍ):ℂ) = -1/τ ∧
    let r := (-I*τ)^(1/2:ℂ)
    eta (S • τ : ℍ) = r * eta τ ∧
    (∀ z, theta (S • τ) (z/τ) = -I * r * e (z^2/(2*τ)) * theta τ z) ∧
    ∀ z j, even (S • τ) (z/τ) j = r * e (z^2/τ) * ∑ i, even τ z i * binary i j

  multiplier_S (τ : ℍ) (v : Plane ℝ) :
    let w := LPerm ℝ S v
    w false = v true ∧ w true = -v false ∧ Z (S • τ) w = Z τ v / τ ∧
    oddNorm (S • τ) w = -I * oddNorm τ v ∧
    ∀ j, evenNorm (S • τ) w j = ∑ i, evenNorm τ v i * binary i j

  multiplier_T (τ : ℍ) (v : Plane ℝ) :
    ((T • τ : ℍ):ℂ) = τ+1 ∧
    let w := LPerm ℝ T v
    w false = v false - v true ∧ w true = v true ∧ Z (T • τ) w = Z τ v ∧
    oddNorm (T • τ) w = e (1/12) * oddNorm τ v ∧
    ∀ j, evenNorm (T • τ) w j = e (-(1/24)) * (evenNorm τ v j * (if j then I else 1))

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

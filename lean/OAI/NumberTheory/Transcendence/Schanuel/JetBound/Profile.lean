module

public import OAI.NumberTheory.Transcendence.Groups.VecSpan
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Connection
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.BaseChange
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Profile
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Evaluation

/-!
# Profiles adapted to jets

Compare two pullbacks of a profile. One restricts moments to a plane, and the other also
evaluates the moments at zero. A certificate supplies an upper estimate for the first
pullback, a lower estimate for the second, and a strict inequality between their degree
sums per row.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking

variable {ι D : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {d : ℕ}
    {u : Ultrafilter D}

/-- Step behavior and degree bounds for the original profile. The
affine comparison in the last field is written up to overall scalar. -/
structure JetProfile (y z : Option ι → K) (m b : ℕ)
    (X : Profile u (Mon (Option ι) d)) : Prop where
  weight : ∀ j, X.wt j ∈ Set.Icc b (b+d)
  dormant : ∀ j, X.dorm.degree j ∈ Set.Icc b (b+d)
  steps : ∃ F : Frame (Mon (Option ι) d) ℂ, X.act = F.map (constGerm u) ∧
    F.Mem 0 (evalVec d 0) ∧
    ∀ v, F.Mem m v →
      affMat d ((2 * Real.pi * Complex.I) • 1) (fun i => (z i : ℂ)) *ᵥ v ∈
        vecSpan K.val.toRingHom (jet d y z m)

/-- Sufficient rate requirements on the active length function. -/
structure Rate (floor : ℝ) (N m : ℕ) (a : ℕ → ℝ) : Prop where
  base : a 0 = 0
  mono : ∀ i j, i ≤ j → j ≤ N → a i ≤ a j
  pay : floor * m ≤ a m

def Certificate (k s : LogScale u) (N m : ℕ) (floor : ℝ)
    {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (X : Profile u I) (M : Matrix I L (UltraGerm u ℤ)) (e : Matrix L Unit (UltraGerm u ℤ)) : Prop :=
  ∃ (C : Profile u I) (V : Profile u L) (T : Profile u Unit),
    C.Tame k s N ∧ V.Tame k s N ∧ T.Tame k s N ∧
    X.Arrow k s C 1 ∧ V.Inj k s C M ∧ T.Arrow k s X (M * e) ∧
    ∀ a, Rate floor N m a → V.degreeSum a < Fintype.card L * T.degreeSum a

/-- Certificates with degree chosen after seeing slope floor, but
before profile, ultrafilter refinement, and thermal realization. -/
def Certificates : Prop :=
  ∀ (ι J : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} (P : ApproxData J y z U) (floor : ℝ),
    0 < floor → ∃ d m : ℕ, 0 < d ∧ d ≤ m ∧
    ∀ {D : Type} {u : Ultrafilter D} (t : Focus P u)
      (k s : LogScale u) (N b : ℕ) (X : Profile u (Mon (Option ι) d)),
      t.Fits k s → m ≤ N → b+d ≤ N → JetProfile y z m b X →
      Certificate k s N m floor X (momentMap d t.p t.W) (evalColumn d 0)

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

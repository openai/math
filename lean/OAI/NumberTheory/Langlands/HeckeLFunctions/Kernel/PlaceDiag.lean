module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.SmoothCoeff
import OAI.NumberTheory.Langlands.RegBasic

/-!
# Coefficient regularization local geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [LocalReg K]

omit [LocalReg K] in
lemma bar_smul_pt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : PlacePt K) (a : TimeGroup K) (b : TimeGroup K → E) :
    bar (a • x) b = bar x (fun z => b (a*z*a⁻¹)) := by
  rw [bar, PlacePt.reg_smul_pt, bar]
  congr 1
  funext z
  simp [normalize]

variable {B : OpenSubgroup K} (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]
    (h : TimeTest)

abbrev diagProfile := localDiag (profile E h) (profile_cyl E h)

lemma diagProfile_invariant (x : PlacePt K) (a : TimeGroup B) :
    atEnds E (0 : Fin 1) 0 (fun _ => a.2) (diagProfile E h (incl B a • x)) =
      diagProfile E h x := by
  let L := (atEnds E (0 : Fin 1) 0 (fun _ => a.2)).restrictScalars ℝ
  change L (bar _ _) = bar _ _
  rw [← ((ok (profile_cyl E h) (incl B a • x)).regular.bar_clm L), bar_smul_pt]
  congr 1
  funext z
  have e : incl B a * z * (incl B a)⁻¹ =
      incl B (atZero a.2) * z * (incl B (atZero a.2))⁻¹ := by
    apply Prod.ext
    · simp
    · rfl
  rw [e]
  exact profile_invariant E h (fun _ => a.2) z

/-- Trace of the unary profile. -/
def localContribution := sliced (diagProfile E h) (tr E)

lemma localContribution_invariant (a : TimeGroup B) (x : PlacePt K) :
    localContribution E h (incl B a • x) = localContribution E h x := by
  change tr E _ = tr E (diagProfile E h x)
  rw [← diagProfile_invariant E h x a, tr_natural]
  rfl

lemma localContribution_eq (x : PlacePt K) :
    localContribution E h x = bar x (sliced (profile E h) (tr E)) := by
  rw [localContribution, diagProfile, sliced_localDiag]; rfl

lemma reading_profile {H : Harmonic K} [Nontrivial H]
    (c : Calibration H) {w}
    (hw : H.KernelGraphE (sliced (profile E h)) w) :
    reading B.index (H.pullRE dd (.id ℂ (EndC E)) w) =
      B.index * deg K (localContribution E h) :=
  reg_reading _ c (profile_cyl E h) hw

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

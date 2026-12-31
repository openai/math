module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Smooth
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Profile
public import OAI.NumberTheory.Langlands.Harmonic.KernelE
public import OAI.NumberTheory.Langlands.Harmonic.Ops

/-!
# Coefficient regularized diagonal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [LocalReg K]
  {H : Harmonic K} [Nontrivial H]

open PTensor

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  {b : C_c(TimeGroup K, E)} {w : H.RE E 2}

omit [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [HasContact K] [LocalReg K] [CompleteSpace E] in
lemma cyl_sliced (hb : CylTest b) (l) : CylTest (sliced b l) :=
  hb.clm (l.restrictScalars ℝ)

lemma sliced_localDiag (hb : CylTest b) (l) :
    sliced (localDiag b hb) l = localDiag _ (cyl_sliced hb l) := by
  ext1 x
  exact ((ok hb x).regular.bar_clm (l.restrictScalars ℝ)).symm

omit [CompleteSpace E] [Nontrivial H] in
lemma reg_existsE [FiniteDimensional ℂ E] (t : H.MixedTrace) (c : Calibration H)
    (hb : CylTest b) : ∃ w, H.KernelGraphE (sliced b) w :=
  (H.exists_kernelGraphE_iff t _).2 fun l => c.smooth (cyl_sliced hb l)

def unaryProfile (u : C_c(PlacePt K, E)) :
    TwistBy E ((Permission.single (TimeGroup K)).DvsC (PlacePt K)) :=
  ((Permission.single (TimeGroup K)).unaryC _ (0 : Fin 1)).comp (sliced u)

lemma reg_dd_slice (c : Calibration H) (hb : CylTest b)
    (hw : H.KernelGraphE (sliced b) w) (l) :
    leftSlice l (H.pullRE dd (.id ℂ E) w) =
      deg K (sliced (localDiag b hb) l) • H.e (0 : Fin 1) := by
  rw [sliced_localDiag, Harmonic.pullRE, leftSlice_map]
  exact reg_diagonal c _ (hw l)

theorem reg_ddE (c : Calibration H) (hb : CylTest b)
    (hw : H.KernelGraphE (sliced b) w) :
    H.KernelE (deg K) (unaryProfile (localDiag b hb)) (H.pullRE dd (.id ℂ E) w) := by
  intro l
  rw [reg_dd_slice c hb hw]
  exact H.kernel_unary _ _ _

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Integral of trace of class. In scalar coordinates (reads component of trace). -/
def reading (n : ℂ) (v : H.RE (EndC E) 1) : ℂ :=
  n * H.q.top (leftSlice (tr E) v)

omit [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [HasContact K] [LocalReg K] [Nontrivial H] in
lemma diag_reading (n : ℂ) (w : H.RE (EndC E) 2) :
    H.diagE E n w = reading n (H.pullRE dd (.id ℂ (EndC E)) w) := by
  change n * H.q.top (leftSlice (.id ℂ ℂ) (H.pullRE dd (tr E) w)) = _
  rw [reading, Harmonic.pullRE, Harmonic.pullRE, leftSlice_map, leftSlice_map]
  rfl

lemma reg_reading (n : ℂ) {b : C_c(TimeGroup K, EndC E)} {w : H.RE (EndC E) 2}
    (c : Calibration H) (hb : CylTest b) (hw : H.KernelGraphE (sliced b) w) :
    reading n (H.pullRE dd (.id ℂ (EndC E)) w) =
      n * deg K (sliced (localDiag b hb) (tr E)) := by
  rw [reading, reg_dd_slice c hb hw]
  rw [show H.e (0 : Fin 1) = H.ornt from rfl, map_smul, H.top_ornt, smul_eq_mul, mul_one]

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

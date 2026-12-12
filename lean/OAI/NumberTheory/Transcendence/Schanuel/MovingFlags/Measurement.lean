module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Disc
public import OAI.NumberTheory.Transcendence.Schanuel.WeightCut.Shift
public import OAI.NumberTheory.Transcendence.Schanuel.Register.MatrixAction
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Operations
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc

/-!
# Measurements of framed filtrations

Each complex coordinate contributes two real components to the length formula. An integral
matrix acts on labels by its transpose, so a strict quotient induces an image and a strict
inclusion induces a preimage. The measurement also respects horizontal discs. See §§L2–4 and
L6 of the Schanuel manuscript.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth WeightCut
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type}

/-- Width for measurements. -/
abbrev screen {u : Ultrafilter ι} (K : LogScale u) (R : ℕ) : ι → ℕ :=
  fun i => WeightCut.band R (K.height i)

/-- Measurements of bounded profiles.
`K` is physical scale, `S` log-specialization scale.
`N` is the maximum degree or weight in profiles.
`R` is the finite measurement radius parameter.
`η` is a lower bound on active lengths per degree step. -/
structure Measurement (B : ScaledFamily ι) (K S : LogScale B.U) (N R : ℕ) (η : ℝ) where
  midscale : IntermediateScale K S
  a : ℕ → ℝ
  a_zero : a 0 = 0
  inc : ∀ j < N, a (j+1) - a j ∈ Set.Icc η 1
  x {I : Type} [Fintype I] [DecidableEq I] :
    Profile B.U I → Register B (screen K R) I
  bandDial {I : Type} [Fintype I] [DecidableEq I]
    {d : WeightScale K} {X : Profile B.U I} (hX : X.ScaledTame d S N) : (x X).Band 0 1
  lengthDial {I : Type} [Fintype I] [DecidableEq I]
    {d : WeightScale K} {X : Profile B.U I} (hX : X.ScaledTame d S N) :
    (x X).length = algebraMap ℝ _ (2 * ((R : ℝ) * Fintype.card I + X.degreeSum a))
  lamp (I : Type) [Fintype I] [DecidableEq I] :
    x (paired (fun _ : I => 0) 1) =
      Register.step B (screen K R) I (fun i => radius R (K.height i))
  arrowDial {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {d : WeightScale K} {X : Profile B.U I} {Y : Profile B.U J}
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    {M : ι → Matrix J I ℤ} (h : X.ScaledArrow d S Y (matrixGerm B.U M)) :
    LimitState.Map (fun i => ComplexDigits.iAct _ (M i)ᵀ) (x Y) (x X)
  backDial {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {d : WeightScale K} {X : Profile B.U I} {Y : Profile B.U J}
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    {M : ι → Matrix J I ℤ} (h : X.Surj K S Y (matrixGerm B.U M)) :
    LimitState.back (fun i => ComplexDigits.iAct _ (M i)ᵀ) 0 (x X) = x Y
  forwardDial {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {d : WeightScale K} {X : Profile B.U I} {Y : Profile B.U J}
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    {M : ι → Matrix J I ℤ} (h : X.Inj K S Y (matrixGerm B.U M)) :
    LimitState.forward (fun i => ComplexDigits.iAct _ (M i)ᵀ) 1 (x Y) = x X
  disc {I : Type} [Fintype I] [DecidableEq I]
    {d : WeightScale K} {X : DiscPoints ι → Profile B.U I} (h : Interpolable d S N X) :
    Disc (fun z => x (X z))

namespace Measurement

variable {B : ScaledFamily ι} {K S : LogScale B.U} {N R : ℕ} {η : ℝ}
  (F : Measurement B K S N R η)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X : Profile B.U I} {Y : Profile B.U J}

lemma band (hX : X.Tame K S N) :
    (F.x X).Band 0 1 :=
  F.bandDial (hX.dial K.dial)

lemma length (hX : X.Tame K S N) :
    (F.x X).length = algebraMap ℝ _ (2 * ((R : ℝ) * Fintype.card I + X.degreeSum F.a)) :=
  F.lengthDial (hX.dial K.dial)

variable {M : ι → Matrix J I ℤ}

lemma arrow (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (h : X.Arrow K S Y (matrixGerm B.U M)) :
    LimitState.Map (fun i => ComplexDigits.iAct _ (M i)ᵀ) (F.x Y) (F.x X) :=
  F.arrowDial (hX.dial K.dial) (hY.dial _) (h.dial _)

lemma back (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (h : X.Surj K S Y (matrixGerm B.U M)) :
    LimitState.back (fun i => ComplexDigits.iAct _ (M i)ᵀ) 0 (F.x X) = F.x Y :=
  F.backDial (hX.dial K.dial) (hY.dial _) h

lemma forward (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (h : X.Inj K S Y (matrixGerm B.U M)) :
    LimitState.forward (fun i => ComplexDigits.iAct _ (M i)ᵀ) 1 (F.x Y) = F.x X :=
  F.forwardDial (hX.dial K.dial) (hY.dial _) h

variable {Y : Profile B.U I}

lemma leDial {d : WeightScale K} (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (h : X.ScaledArrow d S Y 1) : F.x X ≤ F.x Y := by
  have h' := F.arrowDial (M := fun _ => 1) hX hY (by rw [matrixGerm_one]; exact h)
  exact LimitState.le_of_map_id (h'.congr fun _ _ => by rw [transpose_one, ComplexDigits.iAct_one]; rfl)

lemma le (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (h : X.Arrow K S Y 1) : F.x X ≤ F.x Y :=
  F.leDial (hX.dial K.dial) (hY.dial _) (h.dial _)

lemma stable (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (hw : X.wt = Y.wt) (ha : X.act.degree = Y.act.degree)
    (hd : X.dorm.degree = Y.dorm.degree)
    (ha' : K.All .tiny (X.act.mat - Y.act.mat)) (hd' : S.All .low (X.dorm.mat - Y.dorm.mat)) :
    F.x X = F.x Y := by
  have h := F.le hX hY (Profile.Arrow.of_near F.midscale hY hw ha hd ha' hd')
  refine LimitState.eq_of_length_le h (le_of_eq ?_)
  rw [F.length hX, F.length hY]
  unfold Profile.degreeSum
  rw [hw, ha, hd]

end Measurement

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

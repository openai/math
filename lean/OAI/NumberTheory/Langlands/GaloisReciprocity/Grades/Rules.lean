module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Grades.Strip
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Grades.Schur
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FunBase
public import OAI.NumberTheory.Langlands.RankOne
public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
import OAI.NumberTheory.Langlands.Param.CompositeTensor
import OAI.NumberTheory.Langlands.Representative
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# Transfer rules for weight-graded isobars

The rules include all ranks. The sum rule is
already in `Connects.add` (and `total_add`, `read_add`). Degree-zero
Schur (operator 1) is a trivial line, see `degree_zero`. Field
relabeling is the field-iso case of `restrict`; see also `Relabels`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Grades

section
/-! ## fun:main transfers used besides the box product -/

variable {F : Type} [Field F] [NumberField F]

open GlobalLanglandsGroup Param
open Equiv (Perm)

def transferSum (I J : Isobar F) : Isobar F :=
  let n := ![I.rank, J.rank]
  Isobar.transfer ((piStd n 0).prod (piStd n 1)) ![I, J]

def transferDual (I : Isobar F) : Isobar F :=
  Isobar.transfer (piStd (fun _ => I.rank) ()).dual (fun _ => I)

def transferSchur {d : ℕ} (s : Perm (Fin d) → ℤ) (I : Isobar F) : Isobar F :=
  Isobar.transfer ((piStd (fun _ => I.rank) ()).schur s) (fun _ => I)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasCoeff K]
  (h : Fun.MainCoeff K) (e : ClosureHom ℚ F)

include h

private lemma transfer_composite {J : Type} {n : J → ℕ} (r : FRep ℂ (PiGL n)) (I : J → Isobar F)
    (hr : r.IsContinuous) (hI : ∀ j, (I j).rank = n j) :
    IsComposite r (fun j => (I j).globalParam K e) ((Isobar.transfer r I).globalParam K e) := by
  obtain ⟨Q, hQ, c⟩ := h e r I hr hI
  rwa [c.eq]

lemma coeff_transfer_dual (I : Isobar F) :
    (transferDual I).globalParam K e = (I.globalParam K e).dual := by
  let X := piStd (fun _ => I.rank) ()
  obtain ⟨f, hx, hy⟩ := transfer_composite h e X.dual (fun _ => I)
    ((piStd_isContinuous _ _).dual) (by simp)
  rw [FRep.comp_dual] at hy
  apply (iso_rep_iff ..).mp
  exact hy.trans ((hx ()).symm.dual.trans (rep_dual _).symm)

lemma coeff_transfer_schur {d : ℕ} (s : Perm (Fin d) → ℤ) (I : Isobar F) :
    (transferSchur s I).globalParam K e = schur s (I.globalParam K e) := by
  let X := piStd (fun _ => I.rank) ()
  obtain ⟨f, hx, hy⟩ := transfer_composite h e (X.schur s) (fun _ => I)
    (continuous_schur _ (piStd_isContinuous _ _)) (by simp)
  rw [FRep.comp_schur] at hy
  apply (iso_rep_iff ..).mp
  exact hy.trans (((hx ()).symm.schur s).trans (rep_schur ..).symm)

lemma coeff_transfer_sum (I J : Isobar F) :
    (transferSum I J).globalParam K e = I.globalParam K e + J.globalParam K e := by
  let X := piStd ![I.rank, J.rank]
  obtain ⟨f, hx, hy⟩ := transfer_composite h e ((X 0).prod (X 1)) ![I, J]
    ((piStd_isContinuous _ _).prod (piStd_isContinuous _ _)) (by intro i; fin_cases i <;> rfl)
  rw [FRep.comp_prod] at hy
  apply (iso_rep_iff ..).mp
  exact hy.trans (((hx 0).prod (hx 1)).symm.trans (rep_add ..).symm)

end

section
/-! ## The rules -/

open GlobalLanglandsGroup

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasCoeff K]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

open Equiv (Perm)

variable [PeriodRings] (K ι e)

/-- A geometric side, its graded automorphic output, and its ungraded total.
The time-action in P is the grading. -/
def Outcome (X : FRep (QpBar p) (AbsGal F)) (P : Param (ZF K e)) (I : Isobar F) : Prop :=
  ∃ W, Connects ι X W ∧ read K e W = P ∧ total W = I

structure Rules : Prop where
  -- Scope and interpretation.
  assignment {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → X.Semisimple → ∃! W, Connects ι X W
  spec {W : Strip F} {X} (h : Connects ι X W) :
    X.Geometric ∧ X.Semisimple ∧ Tuned K e W ∧
    (total W).rank = X.dim ∧ (X.dim = 0 → W = 0) ∧
    (∀ w, X.HasWeight ι w → W = Finsupp.single w (total W) ∧ IsobarMatch ι X w (total W))
  decodes {W U} :
    Tuned K e W → Tuned K e U → read K e W = read K e U → W = U

  -- Operations (for sums use additivity directly).
  sum_dual_transfers (I J : Isobar F) :
    transferSum I J = I + J ∧ transferDual I = I.dual
  one : Connects ι 1 (Finsupp.single 0 (Isobar.of (UCusp.trivial F)))
  tensor {X Y W U} :
    Connects ι X W → Connects ι Y U →
    Outcome K ι e (X.tensor Y) (read K e W * read K e U) ((total W).box (total U))
  dual {X W} :
    Connects ι X W →
    Outcome K ι e X.dual (read K e W).dual (total W).dual
  schur_rule {X W} {d : ℕ} (s : Perm (Fin d) → ℤ) :
    Connects ι X W →
    Outcome K ι e (X.schur s) (schur s (read K e W)) (transferSchur s (total W))
  restrict {E : Type} [Field E] [NumberField E] {k : ClosureHom ℚ E}
      (a : MotionArc K e k) {X W} :
    Connects ι X W →
    Outcome K ι k (X.galRes a.f) ((read K e W).comp a.map) ((total W).bc a.f.base)
  induce {E : Type} [Field E] [NumberField E] {k : ClosureHom ℚ E}
      (a : MotionArc K k e) {X W} :
    Connects ι X W →
    Outcome K ι k (X.galInd a.f) ((read K e W).ind a.map) ((total W).ai a.f.base)

  -- Single-weight rules.
  weight_tensor {X Y : FRep (QpBar p) (AbsGal F)} {w u} :
    X.HasWeight ι w → Y.HasWeight ι u → (X.tensor Y).HasWeight ι (w + u)
  weights {X : FRep (QpBar p) (AbsGal F)} {w} (hg : X.Geometric) (hw : X.HasWeight ι w) :
    X.dual.HasWeight ι (-w) ∧
    (∀ {d : ℕ} (s : Perm (Fin d) → ℤ), (X.schur s).HasWeight ι (d * w)) ∧
    ∀ {E : Type} [Field E] [NumberField E],
      (∀ f : ClosureHom F E, (X.galRes f).HasWeight ι w) ∧
      (∀ f : ClosureHom E F, (X.galInd f).HasWeight ι w)

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Grades

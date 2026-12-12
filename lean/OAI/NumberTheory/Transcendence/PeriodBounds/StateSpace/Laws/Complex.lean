module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action

/-!
# Complex action laws — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

class LabelLaw : Prop where
  label_one [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (x : ComplexState A t ι) : x.label 1 = x
  label_mul [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g h : Matrix ι ι ℂ} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (x : ComplexState A t ι) :
    x.label (g * h) = (x.label h).label g
  isometry_label [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) : Isometry (label g : ComplexState A t ι → _)
  wMap_label [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) : WMap (label g : ComplexState A t ι → _)
  continuousAt_label [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (p : Matrix ι ι ℂ × ComplexState A t ι) (h : p.1.det ≠ 0) :
    ContinuousAt (Function.uncurry label) p
  localized_label [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι} (hx : x.Localized) {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) :
    (x.label g).Localized
  length_label [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι} (hx : x.Localized) {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) :
    (x.label g).length = x.length - 2 * t.width * Real.log ‖g.det‖
  label_perm [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (e : Equiv.Perm ι) (x : ComplexState A t ι) :
    x.label ((1 : Matrix ι ι ℂ).submatrix e.symm id) = x.creindex e
  label_positive_scalar [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (s : ℝ) (x : ComplexState A t ι) :
    x.label ((Real.exp s : ℂ) • (1 : Matrix ι ι ℂ)) = x.dial s

class LabelBlockLaw : Prop where
  label_creindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) (e : ι ≃ κ) (x : ComplexState A t ι) :
    (x.creindex e).label (Matrix.reindex e e g) = (x.label g).creindex e
  label_ctensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : Matrix ι ι ℂ} {h : Matrix κ κ ℂ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (x : ComplexState A t ι) (y : ComplexState A t κ) :
    (x.ctensor y).label (Matrix.fromBlocks g 0 0 h) = (x.label g).ctensor (y.label h)
  label_cpile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : κ → Matrix ι ι ℂ} (hg : ∀ i, (g i).det ≠ 0) (x : κ → ComplexState A t ι) :
    (cpile x).label ((Matrix.blockDiagonal g).submatrix Prod.swap Prod.swap) =
      cpile (fun i => (x i).label (g i))

class LabelModerateLaw : Prop where
  label_close [Digit] {ι : Type} [Fintype ι] [DecidableEq ι] (w : ℝ) (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : ComplexState A t ι}, x.Close a S →
        ∀ {g : Matrix ι ι ℂ}, Moderate (K * max 1 S) g → (x.label g).Close b S

class WireLaw : Prop where
  wire_one [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (x : ComplexState A t ι) : x.wire 1 = x
  wire_mul [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g h : Matrix ι ι ℂ} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (x : ComplexState A t ι) :
    x.wire (g * h) = (x.wire h).wire g
  isometry_wire [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) : Isometry (wire g : ComplexState A t ι → _)
  wMap_wire [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) : WMap (wire g : ComplexState A t ι → _)
  continuousAt_wire [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (p : Matrix ι ι ℂ × ComplexState A t ι) (h : p.1.det ≠ 0) :
    ContinuousAt (Function.uncurry wire) p
  localized_wire [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι} (hx : x.Localized) {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) :
    (x.wire g).Localized
  length_wire [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : ComplexState A t ι} (hx : x.Localized) {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) :
    (x.wire g).length = x.length + 2 * t.width * Real.log ‖g.det‖
  wire_perm [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (e : Equiv.Perm ι) (x : ComplexState A t ι) :
    x.wire ((1 : Matrix ι ι ℂ).submatrix e.symm id) = x.creindex e
  wire_positive_scalar [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (s : ℝ) (x : ComplexState A t ι) :
    x.wire ((Real.exp s : ℂ) • (1 : Matrix ι ι ℂ)) = x.dial (-s)

class WireBlockLaw : Prop where
  wire_creindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : Matrix ι ι ℂ} (hg : g.det ≠ 0) (e : ι ≃ κ) (x : ComplexState A t ι) :
    (x.creindex e).wire (Matrix.reindex e e g) = (x.wire g).creindex e
  wire_ctensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : Matrix ι ι ℂ} {h : Matrix κ κ ℂ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (x : ComplexState A t ι) (y : ComplexState A t κ) :
    (x.ctensor y).wire (Matrix.fromBlocks g 0 0 h) = (x.wire g).ctensor (y.wire h)
  wire_cpile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : κ → Matrix ι ι ℂ} (hg : ∀ i, (g i).det ≠ 0) (x : κ → ComplexState A t ι) :
    (cpile x).wire ((Matrix.blockDiagonal g).submatrix Prod.swap Prod.swap) =
      cpile (fun i => (x i).wire (g i))

class WireModerateLaw : Prop where
  wire_close [Digit] {ι : Type} [Fintype ι] [DecidableEq ι] (w : ℝ) (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : ComplexState A t ι}, x.Close a S →
        ∀ {g : Matrix ι ι ℂ}, Moderate (K * max 1 S) g → (x.wire g).Close b S

class ContragredientLaw : Prop where
  wire_eq_label [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (x : ComplexState A t ι) (g : Matrix ι ι ℂ) :
    x.wire g = x.label g⁻¹.transpose

class RealifyLaw : Prop where
  det_realify {ι : Type} [Fintype ι] [DecidableEq ι]
      (g : Matrix ι ι ℂ) : (realify g).det = ‖g.det‖ ^ 2

export LabelLaw (label_one label_mul isometry_label wMap_label continuousAt_label
  localized_label length_label label_perm label_positive_scalar)
export LabelBlockLaw (label_creindex label_ctensor label_cpile)
export LabelModerateLaw (label_close)
export WireLaw (wire_one wire_mul isometry_wire wMap_wire continuousAt_wire localized_wire
  length_wire wire_perm wire_positive_scalar)
export WireBlockLaw (wire_creindex wire_ctensor wire_cpile)
export WireModerateLaw (wire_close)
export ContragredientLaw (wire_eq_label)
export RealifyLaw (det_realify)

class ComplexFacts : Prop where
  labelLaw : LabelLaw
  labelBlockLaw : LabelBlockLaw
  labelModerateLaw : LabelModerateLaw
  wireLaw : WireLaw
  wireBlockLaw : WireBlockLaw
  wireModerateLaw : WireModerateLaw
  contragredientLaw : ContragredientLaw
  realifyLaw : RealifyLaw

attribute [instance] ComplexFacts.labelLaw ComplexFacts.labelBlockLaw
  ComplexFacts.labelModerateLaw ComplexFacts.wireLaw ComplexFacts.wireBlockLaw
  ComplexFacts.wireModerateLaw ComplexFacts.contragredientLaw ComplexFacts.realifyLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds

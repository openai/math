module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action

/-!
# Checkpoint for GL laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

class GLBase : Prop where
  act_one [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (x : StateSpace A t ι) : x.act 1 = x
  act_mul [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g h : Matrix ι ι ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (x : StateSpace A t ι) :
    x.act (g * h) = (x.act h).act g
  isometry_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) : Isometry (act g : StateSpace A t ι → _)
  wMap_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) : WMap (act g : StateSpace A t ι → _)
  continuousAt_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (p : Matrix ι ι ℝ × StateSpace A t ι) (h : p.1.det ≠ 0) :
    ContinuousAt (Function.uncurry act) p
  localized_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : StateSpace A t ι} (hx : x.Localized) {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) :
    (x.act g).Localized
  act_perm [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (e : Equiv.Perm ι) (x : StateSpace A t ι) :
    x.act ((1 : Matrix ι ι ℝ).submatrix e.symm id) = x.reindex e
  act_positive_scalar [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (s : ℝ) (x : StateSpace A t ι) :
    x.act ((Real.exp s) • (1 : Matrix ι ι ℝ)) = x.dial s
  act_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (e : ι ≃ κ) (x : StateSpace A t ι) :
    (x.reindex e).act (Matrix.reindex e e g) = (x.act g).reindex e
  act_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : Matrix ι ι ℝ} {h : Matrix κ κ ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).act (Matrix.fromBlocks g 0 0 h) = (x.act g).tensor (y.act h)
  compact [Digit] {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (a : Bond) {s : Set (Matrix ι ι ℝ)}
    (hg : ∀ g ∈ s, g.det ≠ 0) (c : IsCompact s) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ g ∈ s, (x.act g).Close b S
  len_unit [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
    [Fintype ι] [DecidableEq ι]
    {g : Matrix ι ι ℝ} (hg : |g.det| = 1) {x : StateSpace A t ι} (hx : x.Localized) :
    (x.act g).length = x.length

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

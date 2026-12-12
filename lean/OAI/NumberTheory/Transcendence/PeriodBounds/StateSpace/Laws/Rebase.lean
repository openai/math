module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Central shifts (*Arithmetic estimates* §E.4) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

/-! Here we use `rebase` to any interval of the same width. This includes
`StateSpace.shift`, definitionally the rebase to `t.offset s`. -/

class RebaseLaw : Prop where
  restrict_rebase [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {t' : Therm} (h : t.width = t'.width) (B : DigitBand ι) (x : StateSpace A t ι) :
    (x.rebase t').restrict B = A.shift (x.restrict B) (t'.l - t.l)
  rebase_self [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (x : StateSpace A t ι) : x.rebase t = x
  rebase_rebase [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {t' t'' : Therm} (h : t.width = t'.width) (h' : t'.width = t''.width)
      (x : StateSpace A t ι) :
    (x.rebase t').rebase t'' = x.rebase t''
  isometry_rebase [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {t' : Therm} (h : t.width = t'.width) :
    Isometry (rebase t' : StateSpace A t ι → _)
  wMap_rebase [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {t' : Therm} (h : t.width = t'.width) :
    WMap (rebase t' : StateSpace A t ι → _)
  length_rebase [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {t' : Therm} (h : t.width = t'.width) (x : StateSpace A t ι) :
    (x.rebase t').length = x.length
  close_rebase [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {t' : Therm} (h : t.width = t'.width) {x : StateSpace A t ι}
      {a : Bond} {S : ℝ} (hx : x.Close a S) :
    (x.rebase t').Close a S
  localized_rebase [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {t' : Therm} (h : t.width = t'.width) {x : StateSpace A t ι} (hx : x.Localized) :
    (x.rebase t').Localized
  tails_rebase [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {t' : Therm} (h : t.width = t'.width) {x : StateSpace A t ι}
      {a : Bond} {s : Tail} {j : ℤ} (hx : x.Tails a s j) :
    (x.rebase t').Tails a s j
  rebase_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {t' : Therm} (h : t.width = t'.width) {κ : Type} [Finite κ]
      (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).rebase t' = (x.rebase t').tensor (y.rebase t')
  rebase_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {t' : Therm} (h : t.width = t'.width) {κ : Type} [Finite κ]
      (e : ι ≃ κ) (x : StateSpace A t ι) :
    (x.reindex e).rebase t' = (x.rebase t').reindex e
  rebase_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {t' : Therm} (h : t.width = t'.width) {κ : Type} [Finite κ]
      (x : κ → StateSpace A t ι) :
    (pile x).rebase t' = pile (fun i => (x i).rebase t')
  rebase_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι] {t' : Therm} (h : t.width = t'.width)
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x : StateSpace A t ι) :
    (x.act g).rebase t' = (x.rebase t').act g

export RebaseLaw (restrict_rebase rebase_self rebase_rebase isometry_rebase wMap_rebase
  length_rebase close_rebase localized_rebase tails_rebase rebase_tensor rebase_reindex
  rebase_pile rebase_act)

class RebaseFacts : Prop where
  rebaseLaw : RebaseLaw

attribute [instance] RebaseFacts.rebaseLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds

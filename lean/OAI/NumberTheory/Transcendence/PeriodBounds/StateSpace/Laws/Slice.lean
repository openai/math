module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Temperature slicing (*Arithmetic estimates* §E.4b) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

class SliceLaw : Prop where
  sq_slice [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (s : t.Span) (x x' : StateSpace A t ι) :
    dist (x.sliceLow s) (x'.sliceLow s) ^ 2 +
      dist (x.sliceHigh s) (x'.sliceHigh s) ^ 2 ≤
      dist x x' ^ 2
  tendsto_sliceLow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (s : t.Span) (x : StateSpace A t ι) :
    Tendsto (fun B => AmbientSpace.embed (t.bottom s) (Arena.lowOut (x.restrict B) (A.anchor _ s)))
      atTop (𝓝 (x.sliceLow s).val)
  localized_sliceLow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (s : t.Span) {x : StateSpace A t ι} (hx : x.Localized) :
    (x.sliceLow s).Localized
  sliceLow_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι] (s : t.Span)
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x : StateSpace A t ι) :
    (x.act g).sliceLow s = (x.sliceLow s).act g
  sliceLow_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (s : t.Span) (x : StateSpace A t ι) (x' : StateSpace A t κ) :
    (x.tensor x').sliceLow s = (x.sliceLow s).tensor (x'.sliceLow s)
  sliceLow_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (s : t.Span) (e : ι ≃ κ) (x : StateSpace A t ι) :
    (x.reindex e).sliceLow s = (x.sliceLow s).reindex e
  sliceLow_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (s : t.Span) (x : κ → StateSpace A t ι) :
    (pile x).sliceLow s = pile (fun i => (x i).sliceLow s)
  tendsto_sliceHigh [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (s : t.Span) (x : StateSpace A t ι) :
    Tendsto (fun B => AmbientSpace.embed (t.top s) (Arena.highOut (x.restrict B) (A.anchor _ s)))
      atTop (𝓝 (x.sliceHigh s).val)
  localized_sliceHigh [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (s : t.Span) {x : StateSpace A t ι} (hx : x.Localized) :
    (x.sliceHigh s).Localized
  sliceHigh_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι] (s : t.Span)
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x : StateSpace A t ι) :
    (x.act g).sliceHigh s = (x.sliceHigh s).act g
  sliceHigh_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (s : t.Span) (x : StateSpace A t ι) (x' : StateSpace A t κ) :
    (x.tensor x').sliceHigh s = (x.sliceHigh s).tensor (x'.sliceHigh s)
  sliceHigh_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (s : t.Span) (e : ι ≃ κ) (x : StateSpace A t ι) :
    (x.reindex e).sliceHigh s = (x.sliceHigh s).reindex e
  sliceHigh_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (s : t.Span) (x : κ → StateSpace A t ι) :
    (pile x).sliceHigh s = pile (fun i => (x i).sliceHigh s)

class SliceRateLaw : Prop where
  slice_rate [Digit] {ι : Type} [Finite ι] (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} (s : t.Span) {x : StateSpace A t ι}, x.Close a S →
      (x.sliceLow s).Close b S ∧ (x.sliceHigh s).Close b S ∧
      ∀ {n}, b.Ready S n → ∀ {B}, radial n ≤ B →
        dist (x.sliceLow s).val
          (AmbientSpace.embed (t.bottom s) (Arena.lowOut (x.restrict B) (A.anchor _ s))) ≤
          b.fee n ∧
        dist (x.sliceHigh s).val
          (AmbientSpace.embed (t.top s) (Arena.highOut (x.restrict B) (A.anchor _ s))) ≤
          b.fee n

export SliceLaw (sq_slice tendsto_sliceLow localized_sliceLow sliceLow_act sliceLow_tensor
  sliceLow_reindex sliceLow_pile tendsto_sliceHigh localized_sliceHigh sliceHigh_act
  sliceHigh_tensor sliceHigh_reindex sliceHigh_pile)
export SliceRateLaw (slice_rate)

class SliceFacts : Prop where
  sliceLaw : SliceLaw
  sliceRateLaw : SliceRateLaw

attribute [instance] SliceFacts.sliceLaw SliceFacts.sliceRateLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Comparator (*Arithmetic estimates* §E.4a) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

class ComparatorLaw : Prop where
  sq_out [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (x y x' y' : StateSpace A t ι) :
    dist (x.lowOut y) (x'.lowOut y') ^ 2 +
      dist (x.highOut y) (x'.highOut y') ^ 2 ≤
      dist x x' ^ 2 + dist y y' ^ 2
  tendsto_lowOut [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (x y : StateSpace A t ι) :
    Tendsto (fun B => AmbientSpace.embed t (Arena.lowOut (x.restrict B) (y.restrict B)))
      atTop (𝓝 (x.lowOut y).val)
  localized_lowOut [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) :
    (x.lowOut y).Localized
  lowOut_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x y : StateSpace A t ι) :
    (x.act g).lowOut (y.act g) = (x.lowOut y).act g
  lowOut_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (x y : StateSpace A t ι) (x' y' : StateSpace A t κ) :
    (x.tensor x').lowOut (y.tensor y') = (x.lowOut y).tensor (x'.lowOut y')
  lowOut_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (e : ι ≃ κ) (x y : StateSpace A t ι) :
    (x.reindex e).lowOut (y.reindex e) = (x.lowOut y).reindex e
  lowOut_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (x y : κ → StateSpace A t ι) :
    (pile x).lowOut (pile y) = pile (fun i => (x i).lowOut (y i))
  tendsto_highOut [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (x y : StateSpace A t ι) :
    Tendsto (fun B => AmbientSpace.embed t (Arena.highOut (x.restrict B) (y.restrict B)))
      atTop (𝓝 (x.highOut y).val)
  localized_highOut [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) :
    (x.highOut y).Localized
  highOut_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x y : StateSpace A t ι) :
    (x.act g).highOut (y.act g) = (x.highOut y).act g
  highOut_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (x y : StateSpace A t ι) (x' y' : StateSpace A t κ) :
    (x.tensor x').highOut (y.tensor y') = (x.highOut y).tensor (x'.highOut y')
  highOut_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (e : ι ≃ κ) (x y : StateSpace A t ι) :
    (x.reindex e).highOut (y.reindex e) = (x.highOut y).reindex e
  highOut_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (x y : κ → StateSpace A t ι) :
    (pile x).highOut (pile y) = pile (fun i => (x i).highOut (y i))

class ComparatorRateLaw : Prop where
  out_rate [Digit] {ι : Type} [Finite ι] (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x y : StateSpace A t ι}, x.Close a S → y.Close a S →
      (x.lowOut y).Close b S ∧ (x.highOut y).Close b S ∧
      ∀ {n}, b.Ready S n → ∀ {B}, radial n ≤ B →
        dist (x.lowOut y).val
          (AmbientSpace.embed t (Arena.lowOut (x.restrict B) (y.restrict B))) ≤
          b.fee n ∧
        dist (x.highOut y).val
          (AmbientSpace.embed t (Arena.highOut (x.restrict B) (y.restrict B))) ≤
          b.fee n

class SectionLaw : Prop where
  section_out [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (x y : StateSpace A t ι) (b : Matrix ι ι ℝ) :
    let z := (x.tensor y).act
      (Matrix.fromBlocks 1 (-1) b (1 - b))
    z.gradeQ = x.lowOut y ∧ z.gradeK = x.highOut y
  section_normalized [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (x y : StateSpace A t ι) :
    let z := (x.tensor y).act
      ((Real.sqrt 2)⁻¹ • Matrix.fromBlocks (1 : Matrix ι ι ℝ) (-1) 1 1)
    z.gradeQ = x.normalizedLow y ∧ z.gradeK = x.normalizedHigh y
  csection_out [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (x y : ComplexState A t ι) (b : Matrix ι ι ℂ) :
    let z := (x.ctensor y).label
      (Matrix.fromBlocks 1 (-1) b (1 - b))
    z.cgradeQ = x.lowOut y ∧ z.cgradeK = x.highOut y
  csection_normalized [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (x y : ComplexState A t ι) :
    let z := (x.ctensor y).label
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix ι ι ℂ) (-1) 1 1)
    z.cgradeQ = x.normalizedLow y ∧ z.cgradeK = x.normalizedHigh y

export ComparatorLaw (sq_out tendsto_lowOut localized_lowOut lowOut_act lowOut_tensor
  lowOut_reindex lowOut_pile tendsto_highOut localized_highOut highOut_act highOut_tensor
  highOut_reindex highOut_pile)
export ComparatorRateLaw (out_rate)
export SectionLaw (section_out section_normalized csection_out csection_normalized)

class ComparatorFacts : Prop where
  comparatorLaw : ComparatorLaw
  comparatorRateLaw : ComparatorRateLaw
  sectionLaw : SectionLaw

attribute [instance] ComparatorFacts.comparatorLaw ComparatorFacts.comparatorRateLaw
  ComparatorFacts.sectionLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds

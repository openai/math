module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Ops
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Ambient pad (*Arithmetic estimates* §E.1) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace AmbientSpace

abbrev Lives [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι] (x : AmbientSpace A t ι) : Prop :=
  x ∈ ambient A t ι

class AmbientLaw : Prop where
  isometry_embed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (B : DigitBand ι) : Isometry (embed (A := A) (B := B) t)
  wMap_embed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (B : DigitBand ι) : WMap (embed (A := A) (B := B) t)
  embed_grow [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B C : DigitBand ι} (h : C ≤ B) (x : A (Labels C)) :
    embed t (DigitBand.grow t h x) = embed t x
  embed_lives [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B : DigitBand ι} (x : A (Labels B)) : (embed t x).Lives
  body_ambient [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      : StateHull (ambient A t ι)
  body_stage [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (B : DigitBand ι) : StateHull (stage A t B)
  stage_mono [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      : Monotone (stage A t (ι := ι))
  restrict_embed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B : DigitBand ι} (x : A (Labels B)) : (embed t x).restrict B = x
  restrict_le_embed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B C : DigitBand ι} (h : C ≤ B) (x : A (Labels B)) :
    (embed t x).restrict C = DigitBand.crop h x
  restrict_ge_embed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B C : DigitBand ι} (h : C ≤ B) (x : A (Labels C)) :
    (embed t x).restrict B = DigitBand.grow t h x
  dist_restrict [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (B : DigitBand ι) {x y : AmbientSpace A t ι} (hx : x.Lives) (hy : y.Lives) :
    dist (x.restrict B) (y.restrict B) ≤ dist x y
  tendsto_restrict [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : AmbientSpace A t ι} (hx : x.Lives) :
    Tendsto (fun B => embed t (x.restrict B)) atTop (𝓝 x)
  uniform_restrict [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {S : Set (AmbientSpace A t ι)} (hs : IsCompact S) (hl : S ⊆ ambient A t ι) :
    TendstoUniformlyOn (fun B x => embed t (x.restrict B)) id atTop S
  lim_rho [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : AmbientSpace A t ι} (hx : x.Lives) :
    UL.Lim (fun n => x.rho n) x.raw

class StepLaw : Prop where
  steps_lives [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (c : ι → ℤ) : (steps A t c).Lives
  steps_embed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (c : ι → ℤ) {B : DigitBand ι} (hl : B.lo ≤ c) (hh : c ≤ B.hi) :
    steps A t c = embed t (B.steps A t c)
  restrict_steps [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (c : ι → ℤ) (B : DigitBand ι) :
    (steps A t c).restrict B = B.steps A t c
  step_lives [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j : ℤ) : (step A t ι j).Lives
  restrict_step [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j : ℤ) (B : DigitBand ι) :
    (step A t ι j).restrict B = B.step A t j
  length_step [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι] (j : ℤ) :
    (step A t ι j).length = -(Nat.card ι * t.width * j * Real.log Digit.val)
  length_steps [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] (c : ι → ℤ) :
    (steps A t c).length = -(∑ i, t.width * c i * Real.log Digit.val)
  length_embed_sub [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B : DigitBand ι} (x y : A (Labels B)) :
    (embed t x).length - (embed t y).length = A.length x - A.length y
  length_embed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B : DigitBand ι} (hl : B.lo ≤ 0) (hh : 0 ≤ B.hi) (x : A (Labels B)) :
    (embed t x).length = B.len t x
  eventually_length_embed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B : DigitBand ι} (x : A (Labels B)) :
    ∀ᶠ C : DigitBand ι in atTop, C.len t ((embed t x).restrict C) = (embed t x).length
  splitsLow_embed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B : DigitBand ι} (x : A (Labels B)) {c : ι → ℤ}
      (h : c ≤ B.lo) (C : DigitBand ι) :
    (C.cut c).SplitsLow t ((embed t x).restrict C) 0
  splitsHigh_embed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {B : DigitBand ι} (x : A (Labels B)) {c : ι → ℤ}
      (h : B.hi ≤ c) (C : DigitBand ι) :
    (C.cut c).SplitsHigh t ((embed t x).restrict C) 0

class TensorLaw : Prop where
  wMap_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      : WMap₂ (tensor : AmbientSpace A t ι → AmbientSpace A t κ → _)
  sq_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x x' : AmbientSpace A t ι) (y y' : AmbientSpace A t κ) :
    dist (x.tensor y) (x'.tensor y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2
  tensor_lives [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : AmbientSpace A t ι} {y : AmbientSpace A t κ} (hx : x.Lives) (hy : y.Lives) :
    (x.tensor y).Lives
  restrict_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : AmbientSpace A t ι} {y : AmbientSpace A t κ} (hx : x.Lives) (hy : y.Lives)
      (B : DigitBand (ι ⊕ κ)) :
    (x.tensor y).restrict B = B.stitch (x.restrict _) (y.restrict _)
  embed_stitch [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (B : DigitBand (ι ⊕ κ))
      (x : A (Labels (B.pull Sum.inl))) (y : A (Labels (B.pull Sum.inr))) :
    embed t (B.stitch x y) = (embed t x).tensor (embed t y)
  isometry_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) : Isometry (reindex e : AmbientSpace A t ι → _)
  wMap_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) : WMap (reindex e : AmbientSpace A t ι → _)
  reindex_lives [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) {x : AmbientSpace A t ι} (hx : x.Lives) : (x.reindex e).Lives
  restrict_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) {x : AmbientSpace A t ι} (hx : x.Lives) (B : DigitBand κ) :
    (x.reindex e).restrict B = run (B.relabel e).toEquiv (x.restrict (B.pull e))
  embed_relabel [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) (B : DigitBand κ) (x : A (Labels (B.pull e))) :
    embed t (run (B.relabel e).toEquiv x) = (embed t x).reindex e

export AmbientLaw (isometry_embed wMap_embed embed_grow embed_lives body_ambient body_stage
  stage_mono restrict_embed restrict_le_embed restrict_ge_embed dist_restrict tendsto_restrict
  uniform_restrict lim_rho)
export StepLaw (steps_lives steps_embed restrict_steps step_lives restrict_step length_step
  length_steps length_embed_sub length_embed eventually_length_embed splitsLow_embed
  splitsHigh_embed)
export TensorLaw (wMap_tensor sq_tensor tensor_lives restrict_tensor embed_stitch
  isometry_reindex wMap_reindex reindex_lives restrict_reindex embed_relabel)

class AmbientFacts : Prop where
  ambientLaw : AmbientLaw
  stepLaw : StepLaw
  tensorLaw : TensorLaw

attribute [instance] AmbientFacts.ambientLaw AmbientFacts.stepLaw AmbientFacts.tensorLaw

end AmbientSpace
end OAI.NumberTheory.Transcendence.PeriodBounds

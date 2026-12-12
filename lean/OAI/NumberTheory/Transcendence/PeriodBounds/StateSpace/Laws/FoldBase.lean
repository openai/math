module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Fold
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient

/-!
# Replica folds on AmbientSpace — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace AmbientSpace

class FoldBaseLaw : Prop where
  dist_fold [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) (x y : AmbientSpace A t (StateBlocks n × ι)) :
    dist (x.fold j n) (y.fold j n) = dist x y / ((Real.sqrt 2) ^ n)
  fold_spread [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) (x : AmbientSpace A t ι) :
    (x.spread j n).fold j n = x
  spread_fold [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) (x : AmbientSpace A t (StateBlocks n × ι)) :
    (x.fold j n).spread j n = x
  wMap_fold [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) : WMap (fold j n : _ → AmbientSpace A t ι)
  wMap_spread [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) : WMap (spread j n : AmbientSpace A t ι → _)
  embed_fold [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (B : DigitBand ι) (j n : ℕ)
      (x : A (Labels (B.pull (Prod.snd (α := StateBlocks n))))) :
    embed t (B.fold j n x) = fold j n (embed t x)
  lives_fold_iff [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) (x : AmbientSpace A t (StateBlocks n × ι)) :
    (x.fold j n).Lives ↔ x.Lives
  localized_fold_iff [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) (x : AmbientSpace A t (StateBlocks n × ι)) :
    (x.fold j n).Localized ↔ x.Localized
  tendsto_fold [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (n : ℕ) {x : AmbientSpace A t ι} (h : x.Lives) :
    Tendsto (fun j => fold j n (pile (fun _ => x))) atTop (𝓝 x)

class FoldCapsLaw : Prop where
  caps_fold [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι] (B : DigitBand ι) (j n : ℕ)
      (x : A (Labels (B.pull (Prod.snd (α := StateBlocks n))))) (l u : ℝ) :
    Arena.Caps l u (B.fold j n x) ↔ Arena.Caps l u x

export FoldBaseLaw (dist_fold fold_spread spread_fold wMap_fold wMap_spread embed_fold
  lives_fold_iff localized_fold_iff tendsto_fold)
export FoldCapsLaw (caps_fold)

class FoldBaseFacts : Prop where
  foldBaseLaw : FoldBaseLaw
  foldCapsLaw : FoldCapsLaw

attribute [instance] FoldBaseFacts.foldBaseLaw FoldBaseFacts.foldCapsLaw

end AmbientSpace
end OAI.NumberTheory.Transcendence.PeriodBounds

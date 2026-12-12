module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjection

/-!
# *Arithmetic estimates* §E.3d — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

class FoldLaw : Prop where
  dist_fold [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) (x y : StateSpace A t (StateBlocks n × ι)) :
    dist (x.fold j n) (y.fold j n) = dist x y / ((Real.sqrt 2) ^ n)
  fold_spread [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) (x : StateSpace A t ι) :
    (x.spread j n).fold j n = x
  spread_fold [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) (x : StateSpace A t (StateBlocks n × ι)) :
    (x.fold j n).spread j n = x
  val_fold [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) (x : StateSpace A t (StateBlocks n × ι)) :
    (x.fold j n).val = x.val.fold j n
  wMap_fold [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) : WMap (fold j n : _ → StateSpace A t ι)
  wMap_spread [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) : WMap (spread j n : StateSpace A t ι → _)
  localized_fold_iff [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) (x : StateSpace A t (StateBlocks n × ι)) :
    (x.fold j n).Localized ↔ x.Localized
  length_fold [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) {x : StateSpace A t (StateBlocks n × ι)} (h : x.Localized) :
    (x.fold j n).length = x.length / 2 ^ n
  tendsto_fold_power [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (n : ℕ) (x : StateSpace A t ι) :
    Tendsto (fun j => fold j n (x.power (StateBlocks n))) atTop (𝓝 x)

open scoped Kronecker
def addBit {ι : Type} {n : ℕ} (e : StateBlocks (n+1) ≃ Bool × StateBlocks n)
    (g : Matrix (StateBlocks n × ι) (StateBlocks n × ι) ℝ) :=
  let s := (e.prodCongr (Equiv.refl ι)).trans (Equiv.prodAssoc ..)
  ((1 : Matrix Bool Bool ℝ) ⊗ₖ g).submatrix s s

def peelFirst (n : ℕ) : StateBlocks (n+1) ≃ Bool × StateBlocks n :=
  (Fin.consEquiv (fun _ => Bool)).symm

class SpinLaw : Prop where
  det_addBit [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {n : ℕ} (e : StateBlocks (n+1) ≃ Bool × StateBlocks n)
      (g : Matrix (StateBlocks n × ι) (StateBlocks n × ι) ℝ) :
    (addBit e g).det = g.det ^ 2
  spin_longer [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (j n : ℕ) {g : Matrix (StateBlocks n × ι) (StateBlocks n × ι) ℝ}
      (h : |g.det| = 1) (x : StateSpace A t ι) :
    spin j (n+1) (addBit (StateBlocks.peel n) g) x = spin j n g x
  spin_earlier [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (j n : ℕ) {g : Matrix (StateBlocks n × ι) (StateBlocks n × ι) ℝ}
      (h : |g.det| = 1) (x : StateSpace A t ι) :
    spin j (n+1) (addBit (peelFirst n) g) x = spin (j+1) n g x
  spin_repeated [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (j n : ℕ) {g : Matrix ι ι ℝ} (h : |g.det| = 1) (x : StateSpace A t ι) :
    spin j n ((1 : Matrix (StateBlocks n) (StateBlocks n) ℝ) ⊗ₖ g) x = x.act g

export FoldLaw (dist_fold fold_spread spread_fold val_fold wMap_fold wMap_spread
  localized_fold_iff length_fold tendsto_fold_power)
export SpinLaw (det_addBit spin_longer spin_earlier spin_repeated)

class FoldFacts : Prop where
  foldLaw : FoldLaw
  spinLaw : SpinLaw

attribute [instance] FoldFacts.foldLaw FoldFacts.spinLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds

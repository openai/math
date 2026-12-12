module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Ops
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Tensors in the pad (*Arithmetic estimates* §E.1) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

def Bond.fan (a : Bond) (κ : Type) : Bond :=
  { a with amp := √(Nat.card κ) * a.amp, amp_nn := mul_nonneg (Real.sqrt_nonneg _) a.amp_nn }

namespace StateSpace

class ExtLaw : Prop where
  ext_rho [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : StateSpace A t ι} (h : ∀ n, x.rho n = y.rho n) : x = y
  ext_restrict [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : StateSpace A t ι} (h : ∀ B, x.restrict B = y.restrict B) : x = y
  thin [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      [IsEmpty ι] : Subsingleton (StateSpace A t ι)

class ReindexLaw : Prop where
  val_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) (x : StateSpace A t ι) : (x.reindex e).val = x.val.reindex e
  restrict_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) (x : StateSpace A t ι) (B : DigitBand κ) :
    (x.reindex e).restrict B = run (B.relabel e).toEquiv (x.restrict (B.pull e))
  rho_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) (x : StateSpace A t ι) (n : ℕ) :
    (x.reindex e).rho n = run ((radial n).relabel e).toEquiv (x.rho n)
  isometry_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) : Isometry (reindex e : StateSpace A t ι → _)
  wMap_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) : WMap (reindex e : StateSpace A t ι → _)
  length_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) (x : StateSpace A t ι) : (x.reindex e).length = x.length
  close_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {a : Bond} {S : ℝ} {x : StateSpace A t ι} (h : x.Close a S) (e : ι ≃ κ) :
    (x.reindex e).Close a S
  localized_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : StateSpace A t ι} (h : x.Localized) (e : ι ≃ κ) :
    (x.reindex e).Localized
  tails_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {a : Bond} {s : Tail} {j : ℤ} {x : StateSpace A t ι}
      (h : x.Tails a s j) (e : ι ≃ κ) : (x.reindex e).Tails a s j

class TensorLaw : Prop where
  val_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).val = x.val.tensor y.val
  restrict_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x : StateSpace A t ι) (y : StateSpace A t κ) (B : DigitBand (ι ⊕ κ)) :
    (x.tensor y).restrict B = B.stitch (x.restrict _) (y.restrict _)
  rho_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x : StateSpace A t ι) (y : StateSpace A t κ) (n : ℕ) :
    (x.tensor y).rho n = (radial n).stitch (x.rho n) (y.rho n)
  sq_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x x' : StateSpace A t ι) (y y' : StateSpace A t κ) :
    dist (x.tensor y) (x'.tensor y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2
  wMap_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      : WMap₂ (tensor : StateSpace A t ι → StateSpace A t κ → _)
  chord_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x x' : StateSpace A t ι) (y y' : StateSpace A t κ) (s : I) :
    chord (x.tensor y) (x'.tensor y') s = (chord x x' s).tensor (chord y y' s)
  close_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {a b : Bond} {S : ℝ} {x : StateSpace A t ι} {y : StateSpace A t κ}
      (hx : x.Close a S) (hy : y.Close b S) : (x.tensor y).Close (a + b) S
  localized_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : StateSpace A t ι} {y : StateSpace A t κ} (hx : x.Localized) (hy : y.Localized) :
    (x.tensor y).Localized
  length_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : StateSpace A t ι} {y : StateSpace A t κ} (hx : x.Localized) (hy : y.Localized) :
    (x.tensor y).length = x.length + y.length
  tails_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {a b : Bond} {s : Tail} {j : ℤ} {x : StateSpace A t ι} {y : StateSpace A t κ}
      (hx : x.Tails a s j) (hy : y.Tails b s j) : (x.tensor y).Tails (a+b) s j

class PileLaw : Prop where
  val_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x : κ → StateSpace A t ι) : (pile x).val = AmbientSpace.pile (fun i => (x i).val)
  restrict_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x : κ → StateSpace A t ι) (B : DigitBand (κ × ι)) :
    (pile x).restrict B = B.pile (fun i => (x i).restrict _)
  rho_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x : κ → StateSpace A t ι) (n : ℕ) :
    (pile x).rho n = (radial n).pile (fun i => (x i).rho n)
  sq_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι]
      [Fintype κ] (x x' : κ → StateSpace A t ι) :
    dist (pile x) (pile x') ^ 2 = ∑ i, dist (x i) (x' i) ^ 2
  continuous_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      : Continuous (pile : (κ → StateSpace A t ι) → _)
  chord_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x x' : κ → StateSpace A t ι) (s : I) :
    chord (pile x) (pile x') s = pile (fun i => chord (x i) (x' i) s)
  wCenter_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (u : κ → C(Circle, StateSpace A t ι)) (w : C(Circle, StateSpace A t (κ × ι)))
      (h : ∀ z, w z = pile (fun i => u i z)) :
    wCenter w = pile (fun i => wCenter (u i))
  close_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {a : Bond} {S : ℝ} {x : κ → StateSpace A t ι} (h : ∀ i, (x i).Close a S) :
    (pile x).Close (a.fan κ) S
  localized_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : κ → StateSpace A t ι} (h : ∀ i, (x i).Localized) :
    (pile x).Localized
  length_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι]
      [Fintype κ] {x : κ → StateSpace A t ι} (h : ∀ i, (x i).Localized) :
    (pile x).length = ∑ i, (x i).length
  tails_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {a : Bond} {s : Tail} {j : ℤ} {x : κ → StateSpace A t ι}
      (h : ∀ i, (x i).Tails a s j) : (pile x).Tails (a.fan κ) s j

export ExtLaw (ext_rho ext_restrict thin)
export ReindexLaw (val_reindex restrict_reindex rho_reindex isometry_reindex wMap_reindex
  length_reindex close_reindex localized_reindex tails_reindex)
export TensorLaw (val_tensor restrict_tensor rho_tensor sq_tensor wMap_tensor chord_tensor
  close_tensor localized_tensor length_tensor tails_tensor)
export PileLaw (val_pile restrict_pile rho_pile sq_pile continuous_pile chord_pile
  wCenter_pile close_pile localized_pile length_pile tails_pile)

alias Close.tensor := close_tensor
alias Close.reindex := close_reindex
alias Localized.tensor := localized_tensor
alias Localized.reindex := localized_reindex
alias Tails.tensor := tails_tensor
alias Tails.reindex := tails_reindex

class TensorFacts : Prop where
  extLaw : ExtLaw
  reindexLaw : ReindexLaw
  tensorLaw : TensorLaw
  pileLaw : PileLaw

attribute [instance] TensorFacts.extLaw TensorFacts.reindexLaw TensorFacts.tensorLaw
  TensorFacts.pileLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds

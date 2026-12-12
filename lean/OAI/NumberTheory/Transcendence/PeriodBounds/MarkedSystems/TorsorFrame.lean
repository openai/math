module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Tower
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Tags
import OAI.NumberTheory.Transcendence.Shared.PadicMod

/-!
# Realize integral arithmetic transport by levels of torsors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix

variable [Digit]

local notation "p" => Digit.val

variable {I : Type} [DecidableEq I] [Fintype I]

namespace ArithmeticSystem

def toDigitRing (n : ℕ) : GL I ℤ_[p] →* GL I (DigitRing n) :=
  GeneralLinearGroup.map (PadicInt.toZModPow n)

lemma toSpool_low {m n : ℕ} (h : m ≤ n) (g : GL I ℤ_[p]) :
    GeneralLinearGroup.map (DigitRing.low h) (toDigitRing n g) = toDigitRing m g := by
  ext i j : 2
  have := DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) (g.val i j)
  exact this

-- Adapted from the étale sign conventions in IteratedPeriods
lemma locallyConstant_toSpool (n : ℕ) :
    IsLocallyConstant (toDigitRing (I := I) n) := by
  have c : Continuous (fun g : GL I ℤ_[p] => (toDigitRing n g).val) :=
    continuous_matrix fun i j =>
      (PadicInt.continuous_toZModPow n).comp (Units.continuous_val.matrix_elem i j)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  filter_upwards [c.continuousAt.eventually
    (show ∀ᶠ x in nhds _, x = (toDigitRing n g).val by simp [nhds_discrete])] with h e
  exact Units.ext e

variable {H : Hall} {X : ArithmeticSystem p H I}

structure TorsorFrame (h : X.Integral) extends HodgeBounds.Tower I H.A where
  frame (n : ℕ) (s : H.Mark) : Sol (H.loc s).toRingHom (T n)
  continuous_frame (n : ℕ) (a : T n) : Continuous (fun s => frame n s a)
  compat {m n : ℕ} (le : m ≤ n) (s : H.Mark) :
    (frame n s).comp (lower le).ψ = frame m s
  tr_frame (n : ℕ) (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    (T n).pushSol (toDigitRing n (h.trZ s t r)) (r.sol (frame n s)) = frame n t

lemma Integral.reel (h : X.Integral) : Nonempty (TorsorFrame h) := by
  let act n := (toDigitRing n).comp h.onAnchorZ
  let x (n) : Tagged (act n) := (Tagged.nonempty
    ((locallyConstant_toSpool n).comp_continuous h.continuous_onAnchorZ)).some
  choose lower hl using fun {m n : ℕ} (le : m ≤ n) =>
    (x n).map (x m) (GeneralLinearGroup.map (DigitRing.low le))
      (fun _ => toSpool_low le _)
  refine ⟨{
    T := fun n => (x n).T
    lower := lower
    frame := fun n => (x n).frame
    continuous_frame := fun n => (x n).frame_cont
    compat := fun {m n} le => (x n).frame_map (x m) _ (hl le)
    tr_frame := ?_
  }⟩
  intro n s t r
  rw [← Integral.onAnchorZ_moor]
  exact (x n).frame_transport s t r

end ArithmeticSystem
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

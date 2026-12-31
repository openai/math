module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Playback
import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Final review frame

Before a fresh final tempo, picks a natural-number parameter tending
to infinity, usable for e.g. width bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush
open Supply Filter

/-- Index type of the fixed final frame. -/
abbrev Index := (Σ _ : ℕ, MainIdx)

def frame : UFrame Index := UFrame.omega.bindConst mainU

def tempo : Tempo frame := mainTempo.right UFrame.omega

def pawn (s : Index) : ℝ := s.1.succ

lemma pawn_pos (s : Index) : 0 < pawn s := Nat.cast_pos.mpr s.1.succ_pos

lemma pawn_top : Tendsto pawn frame.f atTop := by
  have : Tendsto (fun s : Index => s.1) frame.f atTop :=
    tendsto_atTop.2 fun n =>
      show ∀ᶠ i in UFrame.omega.f, ∀ᶠ _ in mainU.f, n ≤ i from
      (eventually_ge_atTop n).filter_mono UFrame.omega_le_atTop |>.mono fun _ h =>
        Eventually.of_forall fun _ => h
  exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun s => Nat.le_succ _) this)

lemma pawn_frozen {d : Deck frame} (v : d.Valid)
    {a : Card frame} (ha : a ∈ d) (e : a.tempo = tempo) :
    d.epoch.Frozen pawn := by
  apply UFrame.Epoch.Frozen.mono _ (v.design_le ha)
  rw [e]
  refine Eventually.of_forall fun i => ?_
  change ∀ᶠ _ in (mainTempo.design.hi.inn i.2).f, pawn i = pawn i
  exact Eventually.of_forall fun _ => rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Rush

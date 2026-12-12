module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ConstantLattice
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchChart
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ChartInputs
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorFrames

/-!
# Constant block (Hodge structure)

For *Arithmetic estimates* H, §10. The concentrated filtration. Reuses the
polarized-frame and standard filtration machinery.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Dummy

open Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H OAI.NumberTheory.Transcendence.IteratedPeriods Filter

variable {T : Type} [TopologicalSpace T] (I : Type) [DecidableEq I] [Fintype I]

def pure : Filtration I := OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration (fun _ => 0)

def dot : Pairing I := OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairing (fun _ => 0)

variable {I}

def piece (b : T → Pairing I) : ArchChart (brass T I) where
  B y := b ((markedLines T).base y)
  F _ := pure I

lemma dot_frame : PolarizedFlagFrame (dot I) (pure I) (fun _ => 0) 1 :=
  OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.standardPairing_frame _

theorem polarized_dot : Antipodal (dot I) 0 (pure I) := by
  rw [antipodal_iff_conjugateFiltration_eq dot_frame]
  ext r v
  simp [pure, push_one, Groups.mem_conjSub, OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.mem_standardFiltration]

omit [DecidableEq I] in
theorem horizontal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (z : E) :
    VHS.Horizontal (fun _ => pure I) z :=
  ⟨fun _ => Eventually.of_forall fun _ => le_rfl,
    fun _ v hv => ⟨fun _ => v, ⟨analyticAt_const, Eventually.of_forall fun _ => hv⟩, rfl,
      fun _ => by simp⟩⟩

theorem plays (b : T → Pairing I) (hb : IsLocallyConstant b)
    (hp : ∀ t, Antipodal (b t) 0 (pure I)) (N : ℕ) : (piece b).Plays N where
  antipodal _ := hp _
  fits _ := (fits_frame_iff dot_frame _).mpr (by simp [FlagInterpolation.InScale])
  pair_local := hb.comp_continuous (markedLines T).continuous_base
  pair_change x y e := by
    obtain rfl : x = y := Subtype.ext e
    simp [MarkedBlock.turn, MarkedBlock.change_same]
  change _ _ _ := by
    simp [piece, MarkedBlock.turn, brass, push_one]
  horizontal _ z _ _ _ := horizontal z
  tones x _ hot i :=
    (tone_frame_iff dot_frame polarized_dot hot _ (by ext; simp)).mpr
      fun _ h => (h rfl).elim

theorem plays_dot (T : Type) [TopologicalSpace T] (N : ℕ) :
    (piece (fun _ : T => dot I)).Plays N :=
  plays _ (IsLocallyConstant.const _) (fun _ => polarized_dot) _

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Dummy

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ProfileMarks
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.GridBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.BandCompatibility
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags

/-!
# Producing profile stamps from calibrated squares

Solution-side file.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arena LimitStates OAI.NumberTheory.Transcendence.Schanuel MovingFlags Filter Matrix

variable [Digit] [FullBandLaws]
    {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I}

namespace ArchChart

variable [∀ j, (B.arena j).Spry] [Vec.Variations]
    (inputs : Vec.GridInputs)
    {k : LogScale B.U} {N : ℕ} {W : Square B t} (c : GridBounds k N W)
    {E : ArchChart b} (h : E.Plays N)

include inputs c h

theorem Plays.spend
    (x : α → P.Y) (q : I → ℤ) (g : α → OAI.NumberTheory.Transcendence.MumfordTate.Spec.Mat I)
    (hf : ∀ᶠ j in B.U, OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame (E.B (x j)) (E.F (x j)) q (g j)) :
    BandFamily.Good (fun j => E.cp W j (x j)) ∧
    BandFamily.Shows (fun j => E.cp W j (x j)) ((FullBand.cfamily fun i => W.node (q i,0-q i)).wire g) := by
  obtain ⟨speed, grid⟩ := c.1
  have good (i : I) : (W.raw (q i,0-q i)).Good := by
    obtain ⟨j,hj⟩ := hf.exists
    exact grid.good (h.in_grid _ _ ((Vec.Variations.occurs hj _).mpr ⟨i,rfl⟩))
  have units := hf.mono fun j hj => hj.isUnit
  let fam := BandFamily.cfamily fun i => W.raw (q i,0-q i)
  have he : ∀ᶠ j in B.U, fam.wire g j = E.cp W j (x j) := by
    filter_upwards [coins (inputs grid).1,hf] with j hj qj
    exact (h.cp_frame hj _ qj).symm
  have hs := ((BandFamily.Shows.cfamily fun i => (good i).shows).wire units).of_eventuallyEq he
  refine ⟨⟨hs.live.localized, ?_⟩, hs⟩
  filter_upwards [((BandFamily.Good.cfamily good).wire units).maxwell, he]
  exact fun _ mw eq => eq ▸ mw

theorem Plays.stamped : E.Stamped W where
  frame := by
    obtain ⟨s,hs⟩ := c.1
    filter_upwards [coins (inputs hs).1]
    exact fun _ hj x q g hf => h.cp_frame hj x hf
  shows x q g hf := (h.spend inputs c x q g hf).2
  good x := by
    choose q g hf using fun j => Vec.Variations.frame (h.pos (x j))
    have bounds : ∀ᶠ j in B.U, FlagInterpolation.InScale N (q j) :=
      Eventually.of_forall fun j i =>
        (h.in_grid _ _ ((Vec.Variations.occurs (hf j) _).mpr ⟨i,rfl⟩)).1
    obtain ⟨r,_,hr⟩ := FlagInterpolation.freeze_degree bounds
    refine (h.spend inputs c x r g ?_).1
    exact hr.mono fun j hj => hj ▸ hf j

end ArchChart
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arena LimitStates OAI.NumberTheory.Transcendence.Schanuel MovingFlags

theorem profileCalibration_holds [FullBandLaws] [Vec.Variations] (inputs : Vec.GridInputs) : Coat := by
  intro _ _ α B _ _ k N t W c T _ P I _ _ b E h
  exact h.stamped inputs c

def ExistenceOfBudgets : Prop :=
  ∀ [Digit] [Arena.Facts] {α : Type} {B : Batch α} [B.VanishingBatch] [∀ j, (B.arena j).Spry]
    {k : LogScale B.U} (_ : B.Trace k) {N : ℕ} {t : Therm} {W : Square B t} (_ : GridBounds k N W)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} (_ : P.SmallArea)
    {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I} {E : ArchChart b}
    (_ : E.Plays N), E.Solvent k t (E.deposit W) (chime I W)

theorem existenceOfBudgets_holds [FullBandLaws] [Vec.Variations] [Vec.Meter]
    [Vec.Speed] [Vec.MoreSpeed] [StateSpace.ContragredientLaw] [StateSpace.IntegerLaw]
    (inputs : Vec.GridInputs) (fe : Vec.FieldEstimate) : ExistenceOfBudgets := by
  intro _ _ α B _ _ k tr N t W c T _ P sa I _ _ b E h
  obtain ⟨s,hs⟩ := c.1
  exact h.solvent (fun _ => StateSpace.ctensor_cfamily) fe sa tr Vec.Meter.canonical (inputs hs).1
    (hs.good (by simp [Grid.In])) (FullBand.StepAt.cfamily fun _ => c.2)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

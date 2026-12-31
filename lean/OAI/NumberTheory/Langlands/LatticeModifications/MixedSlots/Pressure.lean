module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Profiles
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Pictures
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.DayKit.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
import OAI.NumberTheory.Langlands.LatticeModifications.Spine
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.ConcertClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Trial.Money
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.PowerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Economy
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.GalleryClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Reservoir
import OAI.NumberTheory.Langlands.LatticeModifications.Companion
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.RecordingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.BF.SingularClosure
import OAI.NumberTheory.Langlands.FBLMSConv
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Pressure with mixed slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

open ArithmeticIntersections Arith Wall
open scoped AG.Concrete Concrete

variable [DayKit] {B : Base} [B.Valid] [SlopeTensor B.R]
  {T : PlaceTower} {K : LabelKit} {R : RateAtlas K} {f : Festival B T R}

/-- Mixed-slot pressure statements on this arithmetic, simultaneously. -/
def Reports (f : Festival B T R) : Prop :=
  ∃ m, ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (w : Piece l), Register w f m ∧ Rectifies w f ∧
      Profiles w f

theorem pressure (hf : f.Headliner) : Reports f := by
  have := Reservoir.wellspring_neBot
  obtain ⟨r,v⟩ := statics.exists
  refine ⟨r.min, ?_⟩
  intro F _ _ S p l w
  have := hf.blue
  have := hf.lift
  have := Campus.Close.feedbackKit
  have := haveTrajectory
  have := Campaign.haveLandings'
  obtain ⟨cen,⟨g⟩,sweep,run⟩ := concert hf S p
  have hd := hf.ready p
  have := ShellProof.shellAPI
  have accurate (a : Trial w) t (τ : a.Times) (dur : a.Lengthy τ) :
      a.Accurate f t τ :=
    a.accurate f t dur (fun b => Duration.clear_all (a.valid_r b))
      (fun _ => FB.convolution _)
      (Festival.recorded_of_valid f hf.screen hf.rate (Set.mem_univ _) hd.calibrated)
      hd (FeedbackKit.feedback _ hd.rigorous)
  refine ⟨?_, rectifies f hd.calibrated.choir,
    fun a t τ dur => (accurate a t τ dur).profile g⟩
  refine (v w).register fun a t τ dur => ?_
  apply (powered a (tuned w) hd.rigorous run sweep).reads
  exact (accurate a t τ dur).recordable g

/-- In particular applies to the *same* festival as in Pressure launch. -/
theorem forPalace (v : Palace S) [v.Excellent] : Reports v.f := by
  exact pressure v.headliner

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

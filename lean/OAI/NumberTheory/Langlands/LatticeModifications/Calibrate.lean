module

public import OAI.NumberTheory.Langlands.FestivalAPI
import OAI.NumberTheory.Langlands.VoiceSound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGoodPull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid

/-!
# Calibration proof
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections EN Arith Meters Compression

/-- Producing the master tuner from width availability. -/
theorem makeTunerAPI (h : ∀ (ι : Type) [Fintype ι], Nonempty (Width ι)) :
    TunerAPI := by
  obtain ⟨n,hn⟩ := exists_nat_gt thermalC
  refine ⟨⟨⟨⟨n+1, by omega⟩, fun ι _ => (h ι).some⟩, ?_⟩⟩
  exact hn.le.trans (by exact_mod_cast n.le_succ)

namespace Festival

open CategoryTheory.Langlands

/-- Thermal clearance along the solar map gives a common calibration. -/
def Star : Prop :=
  ∀ {R : Arith} (N : Sky finiteKit R) [N.Good] (w : PosReal),
    HasRate N.gen w →
    Compression.Good N.gen w ∧
    ∀ {v : R.Place} (e : v.Eval),
      Compression.Good (N.fiber e) w ∧ SameConstants N.gen (N.fiber e) w w

section
variable [TunerAPI] [ThermalAPI]

theorem bounded_main {H : Geo finiteKit} {w : ℝ} (h : Compression.Good H w) :
    BoundedSpeed (fun m => speed H w (mainTuner.scale m)) := by
  have hc : 0 < thermalC := zero_lt_one.trans_le one_le_thermalC
  have ht := mul_pos hc (hc.trans_le mainTuner_spec)
  refine ⟨_, inv_pos.mpr ht, fun m => ⟨?_, by rw [inv_inv]; exact h.thermal.upper _⟩⟩
  apply le_trans _ (h.thermal.speed_lower _ mainTuner_spec)
  exact inv_anti₀ hc
    (le_mul_of_one_le_right hc.le (one_le_thermalC.trans mainTuner_spec))

end

variable [GenericKit.{0}] [VelocityKit.{0}] [HaveSys]
    {B : Base} [Coherent B.R] [SlopeTensor B.R] [NeutralTensor B.R]
    {T : PlaceTower} {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}

theorem to_ready (f : Festival B T R) [(B.prime p).Central]
    [f.lift.Sound] (hc : f.Calibrated p) : f.Ready p := by
  have mem {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
      (s : SkySample (B.prime p) C) (hs : s.Actual) :
      (f.fleet p).Member (f.soloist s) :=
    ⟨⟨hc.choir s.e, f.lift.vocal_good s, inferInstance, fun x => hs _ _⟩,
      f.has_soloist s hs⟩
  refine ⟨hc, ⟨?_,?_⟩, @mem⟩
  · intro _ _ _ _ _ _ _ _ D
    rintro ⟨_, s, _, rfl⟩
    exact ⟨rfl,hc.choir _,hc.lam_fiber _⟩
  · intro _ _ _ _ _ _ _ _ D
    rintro ⟨_, s, hs, rfl⟩
    exact ⟨f.soloist s,rfl,(mem s hs).toValid⟩

end Festival

open Festival

theorem makeFestivalAPI [ThermalAPI] [ThermalNaturalAPI] [Digit.API] (star : Star) :
    FestivalAPI where
  ready := by
    intro _ _ _ _ B _ _ _ T K R N p _ M E r G _ hm hr hp
    have := G.blue
    let f := M.festival G
    change f.Ready p
    have : f.lift.Sound := show G.Sound from inferInstance
    have data (w : PosReal) := star (N.pull (R w)) w
      (fun A => (hm.slot w (hr w)).rate_eq A)
    have genGood (w : PosReal) : Compression.Good (N.gen.pull (R w)) w := (data w).1
    have choir (e : (B.prime p).Eval) : (M.choir e).Valid := by
      refine ⟨inferInstance, fun w => ?_, ?_⟩
      · have ht := ((data w).2 e).1
        exact ⟨Physical.valid ((hm.slot w (hr w)).good_eval hp e) ht.pos ht.rate, ht⟩
      · intro a b w he D U
        exact (hm.good_eval hp e).join_sample ⟨D,U⟩ he
    apply to_ready
    refine ⟨?_, fun w e => ((data w).2 e).2, genGood, choir⟩
    intro w m
    have h := ThermalNaturalAPI.constants (fun w => N.gen.pull (R w)) genGood
      (fun _ _ => ⟨R.splice N.gen rfl⟩) w 1
    have l : f.lam = _ := (bounded_main (genGood 1)).safe
    rw [l]
    exact congrFun h.speed_eq (mainTuner.scale m)

end OAI.NumberTheory.Langlands.LatticeModifications

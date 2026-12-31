module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Strike
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Lantern
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Encore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Hut
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.CanonWarm

/-! The episode test (`AtPeak`) at any strike. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

open ArithmeticIntersections Arith ArithmeticShtukas Choreo PIT Supply Cuisine Solo Lease

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}] {W : Palace S} {D : Daylight S} {d : Iris.Dealer S}

/-- Joint encore and broadcast at each strong donor. -/
def Kindling (W : Palace S) (D : Daylight S) (d : Iris.Dealer S) : Prop :=
  ∀ P : Stay W,
    ∃ (h : P.act.Warranty W.shop P.l (W.fleet P.p))
      (sx : h.tape.Slot (W.fleet P.p)),
      Encore D (Gig.hut W P.l h.polished) sx ∧ h.tape.Broadcast (W.fleet P.p) d

variable (P : Stay W) {a : S.QuakeShape} {t : Terrain P.l fun _ => a} {g : Tune P.l a}
variable {x y : Qty} {z : Worth.Mask S} {q cost : ℝ}

theorem Kindling.peak [Loom] (k : Kindling W D d) (hit : Strike d t g x y z q cost) :
    ∃ pol, AtPeak P t g 1 pol (Gig.hut W P.l pol).still D
      (lantern _ g.pair x y z q cost) := by
  obtain ⟨h,sx,eplay,cast⟩ := k P
  refine ⟨h.polished,?_⟩
  intro J V w e c air _ r high
  have paid := eplay air (show (0:ℚ) < 1 from zero_lt_one)
  have awake := awash high.lo hit.left hit.right high.ready high.active.switching
  apply pg_canon air (fun _ => rfl) hit awake (paid.singsHigh high)
  intro i b
  have ci : Rush.frame.CI := by unfold Rush.frame; infer_instance
  exact @cast _ _ _ _ _ rfl ci (paid.paid i b).playing _ zero_lt_one _
    ((worth_self z).symm ▸ hit.charge)

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge

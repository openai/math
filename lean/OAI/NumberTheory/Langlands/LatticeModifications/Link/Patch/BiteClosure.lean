module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bite
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.CatkinClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.KettleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Close
import OAI.NumberTheory.Langlands.LatticeModifications.Link.FeastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Link.TablesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.DeputyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ApronProof
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.RepClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.MintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.MatteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.EndsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.LoomClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara.RibbonClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Fanfare
import OAI.NumberTheory.Langlands.LatticeModifications.StudioInsulation
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PlumbClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.Deal
import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.BiteLift

/-! Closure: contact-pressure lower bite at one arm. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
open Wall Closure

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {K : LabelKit} {R : RateAtlas K} {H : Fleet R p} {L : Patch l}

/-- Bite estimate for the configured matched patch in the indicated regime. Positive clock dimension explicit for API stability
(also implied by fit). -/
theorem awake (rig : H.Rigorous) (sw : Fleet.SweepLaw.{0} H)
    (_hd : 0 < S.clock.totalDim) (hs : S.Strong p)
    (h : L.Fit) (rat : L.Rational) : L.Bite H := by
  let R₁ := l.roster Unit
  have := AG.chartDim R₁.k
  have := R₁.toGround.meadowQPTheorem
  have := roomLawTheorem R₁
  have := wingIsolationTheorem R₁
  have := haveLocale
  have := haveBridge
  have := haveRep
  have := banquetLaw h.shape
  have := tablesLaw h.shape
  have := rigMatteAPI h.shape
  have := endsAPI h.shape
  have := loomAPI h.shape
  have := harnessLaw h.shape fun j => Fintype.card_pos_iff.mp
    ((h.panel j).trans_eq (Step.card_upperIdx _).symm)
  have := mintPlane l
  have := FieldSetup.Tiara.transferAPI
  have := plumbAxleLaw h.shape
  have := Axle.deputyLaw h.shape.duo
  have st : Steady l := (Crochet.eventually_deal_size l).mono fun _ get e => ⟨_,_,get e⟩
  exact play (soundproof h) l.apronWide (rehearse h st rat)
    (fridge rig sw hs l) (catkin rig sw hs l) Keep.castel

/-- Bite estimate also for real velocities, by perturbing upwards. -/
theorem awake_real (rig : H.Rigorous) (sw : Fleet.SweepLaw.{0} H)
    (hs : S.Strong p) (h : L.Fit) : L.Bite H := by
  exact via_rational (fun _ => awake rig sw h.panels hs) h

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch.Stellar.DuskStellar
public import OAI.NumberTheory.Langlands.LatticeModifications.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style
public import OAI.NumberTheory.Langlands.LatticeModifications.Basin.Table
import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit.Pylon
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.Far
import OAI.NumberTheory.Langlands.LatticeModifications.Trip
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.DulcimerBase
import OAI.NumberTheory.Langlands.LatticeModifications.TrackClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.MaxClosure

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit.Coastal

open ArithmeticIntersections Arith Supply FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dusk Basin Twilight

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S} [W.Excellent] {T : Tower W.B} [T.Valid]
  [T.ProductLaws] [LevelPolicy T.K] [HasPicard T.K]
  {R : Type} {z : Table W T R} {a n}
  {m : (z.lineup a n).Seal} {e : Exhibit (z.lineup a n) m}

theorem light (c : e.Coastal)
    (le : z.level.H ≤ (gal W T).H) (star : z.watch.Stellar)
    (ord : a.Ordinary) (J : S.Leg → Bool) {f : Face} {X : Col → S.clock.Color}
    (short : ∀ d, (Style.mk a J).Short (z.donor d).p f X)
    (x : e.s.I → ℤ) (y) (hy : y ∈ e.market) :
    (z.lineup a n).Light f X (e.point x) y := by
  let := HaveSilver.proved
  let := S.instrumentLaw
  refine c.light_of_reinforced le star.le ?_ ord J short x y hy
  apply Pit.reinforcement star.forecast star.tuned
  exact (level W T).cover_near _ star.le

theorem bright (c : e.Coastal)
    (le : z.level.H ≤ (gal W T).H) (star : z.watch.Stellar)
    (ord : a.Ordinary) (J : S.Leg → Bool) {f : Face} {X : Col → S.clock.Color}
    (short : ∀ d, (Style.mk a J).Short (z.donor d).p f X) :
    e.Bright f X := by
  intro x y hy _ _ sip
  exact c.light le star ord J (fun d => sip.short d (short d)) x y hy

end OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit.Coastal

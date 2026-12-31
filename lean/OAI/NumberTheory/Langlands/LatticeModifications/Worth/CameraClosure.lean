module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Companion
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.LayoutClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Earns.Finish
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VitalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Shooting
import OAI.NumberTheory.Langlands.LatticeModifications.EagleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnPeak.VentClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Fare
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.ShelfClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.TubularClosure

/-! # Camera -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {H : Fleet R p}
  {S : FieldSetup F}

open scoped Concrete Wall.OnPeak

theorem camera (rig : H.Rigorous) (sweep : H.SweepLaw.{0})
    (dim : 0 < S.clock.totalDim) (hs : S.Strong p)
    (pos : ∀ i, 0 < S.clock.dim i) (l : S.Scope p) :
    Camera H l := by
  have := haveLocale
  have := Campaign.haveLayout
  have := Campaign.haveLandings'
  have := Wall.OnPeak.ventLaw
  obtain ⟨g,imp⟩ := exists_sovereign
  have supply : Openings l :=
    openings pos (fun Ω hp h =>
      l.exists_imprint_average Ω h (by simpa only [mass, inf_idem] using hp)) imp.reigns
      (fun a => ⟨_,(imp.prosperous a).deals⟩)
  exact supply.camera (Closure.vital rig sweep hs l) (tubular sweep l)
    (CloseBox.shelfLaw rig sweep dim hs l)

end OAI.NumberTheory.Langlands.LatticeModifications.Worth

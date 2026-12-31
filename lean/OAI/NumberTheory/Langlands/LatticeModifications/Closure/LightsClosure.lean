module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Lights.Illume
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ParadeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VitalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.FeetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.InkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.OrthoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.AxisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.IceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.KitProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Lantern
import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Day.Transit
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SellerClosure

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {N : LabelKit} {R : RateAtlas N}
  {f : Fleet R p}

open FieldSetup.Scope

theorem sconceLightsWith (rig : f.Rigorous) (l : S.Scope p)
    (heart : ∀ (u : Sconce.Fixture f) (h : Sconce.Hall u l) P,
      h.r.Hot u.U h.A P u.v (h.tone P)) : Sconce.Lights f l := by
  have := haveTrajectory
  have := haveLocale
  have sd : Sconce.Hall.Seeds f l := ⟨S.okLie, fun q => (Quake.axisAPI q).toAhead,
    Rates.Close.icingPlus rig l, CloseBox.chronicle rig l⟩
  exact {
    passage := by
      intro u h d t n ap hp
      exact Sconce.Hall.Day.transit t hp
    pace := by
      intro u h d n ap hp
      exact Sconce.Hall.Day.paced hp.slower
    radius := fun _ sp => sp.radius sd
    kit := fun _ => Wall.Ordnance.kitLaw _
    parade := exists_parade l
    heart := heart
    seller := sellerLawWithout rig l
    covers := CloseBox.covers l
    pin := CloseBox.singlePinLaw rig l }

open scoped Sconce

theorem sconceLights (rig : f.Rigorous) (sw : f.SweepLaw.{0})
    (hs : S.Strong p) (l : S.Scope p) :
    Sconce.Lights f l := by
  refine sconceLightsWith rig l ?_
  intro u h P
  exact (vital rig sw hs l _ _ u.has u.v P h.valid (h.cap P)).1 (by
    rw [funext u.width]; exact tendsto_const_nhds)

end OAI.NumberTheory.Langlands.LatticeModifications.Closure

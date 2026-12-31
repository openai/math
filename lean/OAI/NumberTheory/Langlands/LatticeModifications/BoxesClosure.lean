module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesRadio
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Glass.World
import OAI.NumberTheory.Langlands.LatticeModifications.Glass.CurtainCall
import OAI.NumberTheory.Langlands.LatticeModifications.Years.BoxesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.SongClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.OrthoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw.ChiselClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Rigorous.EndsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Rigorous.OpensClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.AxisClosure

/-!
# Box pressure: closure wiring

Wire Box pressure tuning to Maker and Radio through Session. High dependencies.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

universe u

/-- Tuning for box law. -/
def maker : Crystal.Tuning := by
  exact Crystal.Singer.book Crystal.Singer.water

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {p : Nat.Primes} {f : Fleet R p} [Serre.Available.{u}]

private theorem venue
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    (h : f.Rigorous) (hs : f.SweepLaw.{u}) (l : S.Scope p) :
    Glass.Loft f ∧ Glass.Pier.{u} f l := by
  let := haveTrajectory
  exact
    ⟨{ rig := h
       rank := h.rankLaw },
     { ok := S.okLie
       ahead := fun q => (FieldSetup.Scope.Quake.axisAPI q).toAhead
       studio := hs.studio l
       ends := h.ends l
       gems := CloseBox.gems h l
       tint := CloseBox.tint h l }⟩

theorem Fleet.Rigorous.boxLaw (h : f.Rigorous) (hs : f.SweepLaw.{u}) :
    f.BoxLaw.{u} maker := by
  intro F _ _ S l
  let := CloseBox.stucco.{u} S
  obtain ⟨loft, pier⟩ := venue h hs l
  let : Years.SaleAPI.{u} := Years.saleAPI
  refine Glass.world loft pier (CloseBox.opal h l) (h.opens l) ?_
  intro y I U _ r C _ _ _ _ _ _ _ _ _ _ P v b fc
  exact Chorale.stageShow Crystal.Singer.proficient (Glass.chorus pier (h.slowService l) fc)

theorem Fleet.Rigorous.radio {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    (h : f.Rigorous) (hs : f.SweepLaw.{u}) (l : S.Scope p) : f.Radio.{u} l := by
  let := CloseBox.stucco.{u} S
  obtain ⟨loft, pier⟩ := venue h hs l
  intro _ _ _ _ _ P _ _ _ _ _ hv
  exact pier.radio loft P hv

end OAI.NumberTheory.Langlands.LatticeModifications

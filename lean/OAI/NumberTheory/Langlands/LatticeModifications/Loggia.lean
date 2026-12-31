module

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Strong
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Beaming.Dip
public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel
public import OAI.NumberTheory.Langlands.LatticeModifications.Soaked

/-!
# Era point-law package on an arithmetic world

A single daylight choice backing lease point physics and peers on all
eligible actual terrains and also paying via KH sites at approved crowns.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Terrain

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]

lemma Notary.Treaty.weaken {B : Backdrop} {g g' : ∀ o : Outpost B, S.Scope o.p → Prop}
    {D : Daylight S} (t : Treaty D g) (h : ∀ {o l}, g' o l → g o l) :
    Treaty D g' where
  settles a := t.settles (h a)
  leads a b := t.leads (h a) (h b)

variable [HaveSun] [Wires.ExtensionKit.{0,0}]

structure Atrium.Solarium (W : Atrium S) (c : Census) (D : Daylight S) : Prop where
  beaming : D.Beaming c
  bright {o l} : W.good o l → o.Bright l D
  prismatic {o l} : W.good o l →
    ∀ {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I} {T : I → Terrain l y} {t z A},
      (land T t z).Valid U A → (land T t z).Prismatic U A (cap o T t z A)
  treaty : Notary.Treaty D W.good

end OAI.NumberTheory.Langlands.LatticeModifications

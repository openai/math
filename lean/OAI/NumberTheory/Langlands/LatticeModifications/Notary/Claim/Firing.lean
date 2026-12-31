module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel
public import OAI.NumberTheory.Langlands.LatticeModifications.Yellow
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.PointHinge
import OAI.NumberTheory.Langlands.LatticeModifications.PointKiln
import OAI.NumberTheory.Langlands.LatticeModifications.Batch.Pinch
import OAI.NumberTheory.Langlands.LatticeModifications.Batch.Tasting

/-! Fire kiln of two missions. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim

open Batch

variable [GenericKit.{0}] [VelocityKit.{0}]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {I : Type} {T : I → WireSys B.N}
  {U : UFrame I}
  {D : Daylight S}

def tray (p : Claim S T) (z : I → Badge → ℕ) (A W : Badges) :
    Tray T (fun i => B.limb S (z i) A) (fun i => B.limb S (z i) W) where
  o := p.o
  lag i := (p.run i).I
  wait i := (p.run i).U
  j i := (p.run i).crossing
  P := (p.lease z A).job
  Q := (p.lease z W).job
  yaw := p.u

variable {z : I → Badge → ℕ} {A W : Badges} {p q : Claim S T}

lemma tray_ready (g : p.Glow D U z A) {h : Accessory B S z A W} (coat : p.Dressed U h) :
    (tray p z A W).Ready U h := by
  obtain ⟨_,_,hu⟩ := g.dawn
  exact ⟨hu.1,g.works,coat,(g.live.session p.fleck hu.1).budget⟩

variable [Serre.Available.{0}] [∀ i, (T i).Attained]
  (g : p.Glow D U z A) (g' : q.Glow D U z A)
  (b : p.o.Bright p.l D) (b' : q.o.Bright q.l D)

include g g' b b'

lemma kiln {η : ℝ} (w : Pilot U z A p q η W) : Kiln U z A p q η := by
  have := g.ci
  have := (p.run.down U).ci
  obtain ⟨h,coat,coat'⟩ := w.both_dressed g g' b b'
  have t := tray_ready g coat
  obtain ⟨K,big,big',sm,cap⟩ := w.sensor
  have k : Keep (p.run.during U) (p.lease z A).job (p.lease z W).job p.u η :=
    keep t.coat (fun _ => b.projects) t.yaw big sm cap
  refine ⟨?_,k.silver,fun ε roomy =>
    t.duet (tray_ready g' coat') b.projects roomy big sm big'⟩
  obtain ⟨_,m,_⟩ := g.dawn
  obtain ⟨_,f⟩ := m.firstLight
  obtain ⟨_,pay⟩ := w.paid
  exact k.relay (fun _ => b.roof w.first.live.valid m.ordinary (w.slots.trans m.slots)
    m.native f) pay

public lemma daisy (y : Yellow U z A p q) : Daisy U z A p q :=
  daisy_of_kiln b g y (fun _ _ _ => kiln g g' b b')

end OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim

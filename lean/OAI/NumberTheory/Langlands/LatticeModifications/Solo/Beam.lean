module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.Install
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
public import OAI.NumberTheory.Langlands.LatticeModifications.Plash
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit

import OAI.NumberTheory.Langlands.LatticeModifications.Silk
import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Treasury.CandelEnlarge
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Radiate

/-!
# Beam qualifications for an appointment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable {I J : Type} {U : UFrame I} {V : UFrame J}

open XP

open Dust

section Align

variable [ChartKit] {s : ℕ → ℕ} {g : Face} {r : ℝ}

lemma Seat.aligns [Reamp.{0}] (x : Seat W) (o : x.Opals) (h : x.actor.Ready)
    {m n} (k : (x.years I).Incl U (x.dials I) s g m n r) :
    ∀ᶠ i in U.f, (x.lights o I i).Aligns g (m i) (n i) := by
  filter_upwards [k.src.choose_spec.sound, k.tgt.choose_spec.sound, k.aug.enlarges]
    with i ha hb e
  exact (o.sound ..).aligns h _ ha hb e g

lemma Donor.aligns [VelocityKit.{0}] (D : Donor W) (pol : D.act.Polished) (q : D.Opals)
    (h : (D.plate pol).actor.Ready) {w m n}
    (k : ((D.film pol).years w).Incl U ((D.plate pol).buttons w) s g m n r) :
    ∀ᶠ i in U.f, (D.lights pol q w i).Aligns g (m i) (n i) := by
  filter_upwards [k.src.choose_spec.sound, k.tgt.choose_spec.sound, k.aug.enlarges]
    with i ha hb e
  exact (q.sound W.shop (D.tailor pol)).aligns h _ ha hb e g

end Align

namespace Pulp

lemma through (P : Pulp W) (o : P.seat.Opals) (V : UFrame J) :
    o.Through (WireSys.facet V (P.ray J)) (fun _ => P.gift o) := by
  intro c w
  apply tendsto_const_nhds.congr
  exact fun _ => (dist_self _).symm

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [W.Installed] [W.Equipped] [RankQuotients.{0}]
  {P : Pulp W} {pol : P.act.Polished}

theorem Duty.radiate (h : P.Duty pol)
    {b : U.Branch V} {w : J → ℝ} (far : b.Far w)
    (g : Face) (o : P.seat.Opals) (m n) :
    Twinkles (P.shift pol b w).calendar g (P.seat.lights o I) (P.glimmer pol o w) m n ∧
    Plashes (P.shift pol b w).calendar g (P.seat.lights o I) (P.glimmer pol o w) m n := by
  have a := (W.silk_actual P.p P.e).of_emb P.turn
  exact Hallway.Done.radiate (o := fun _ => o) (q := fun _ => P.gift o)
    W.official ⟨a.conductive _, (a.keyed _).key.shiny.toStaffed⟩
    (h.done far)
    (fun _ => ⟨W.poster_conductive .., (W.poster_keyed ..).key.shiny.toStaffed⟩)
    (.of_forall fun _ => P.through o _) g m n

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo

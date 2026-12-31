module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Jingle

/-!
# Signets and the joint exchange

Diadem-by-block compatible with signets and defining the joint ordnance
(`d.A`); the joint headers exchange panels to go between left and right
chambers according to the joint rattle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall

/-- Open signets for all blocks, with one classical parameter and one floor. -/
structure Stamp (w : Piece l) where
  signet (b : w.B) : Signet ((w.key b).scope l) (w.Slots b)
  t : unitBall l.field.K
  eq_t (b) : (signet b).t = t
  opens (b) : (signet b).Opens (w.rise b)
  floor : ℕ

namespace Stamp

variable (d : Stamp w)

abbrev diadem (b) : Diadem (w.rise b) := ⟨d.signet b, d.floor⟩

def Fits (z : w.Tags) : Prop := ∀ b, (d.signet b).Fits (z b)

abbrev depth : ℝ := - Real.log ‖d.t‖

lemma depth_eq (b : w.B) : d.depth = (d.signet b).depth := by
  unfold depth
  rw [← d.eq_t b]; rfl

lemma positive : 0 < d.depth := by
  obtain ⟨b⟩ := w.nonempty
  rw [d.depth_eq b]
  exact (d.signet b).positive

abbrev ord (s : w.Face) : Ordnance (w.shape s) where
  D := w.setting
  T :=
    { q := w.panels s fun b => ((d.diadem b).ord (s b)).T.q
      vanishes := fun j => ((d.diadem j.1.1).ord (s j.1.1)).T.vanishes ⟨j.1.2, j.2⟩ }
  N := w.panels s fun b => ((d.diadem b).ord (s b)).N
  floor := d.floor
  depth := d.depth
  positive := d.positive

abbrev A := d.ord w.base

abbrev rattle : (w.shape w.base).Rattle :=
  ⟨fun i => ((d.diadem i.1).rattle (d.opens i.1)).tip i.2⟩

lemma active (s : w.Face) (z : w.Tags) (h : d.Fits z) :
    (d.ord s).Active (w.scene s z) d.t := by
  have g (b : w.B) : ((d.diadem b).ord (s b)).Active
      ((w.rise b).scene (s b) (z b)) d.t := by
    rw [← d.eq_t b]
    exact (d.signet b).active _ _ _ _ (h b)
  choose e he using fun b => (g b).compatible
  obtain ⟨b⟩ := w.nonempty
  exact ⟨(g b).nonzero, (g b).small, rfl, w.panels s e, fun j => he j.1.1 ⟨j.1.2, j.2⟩⟩

end Stamp
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

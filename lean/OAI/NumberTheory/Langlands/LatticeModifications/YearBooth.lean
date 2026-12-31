module

public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.Speaker
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stem
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Maple

/-!
# Lobby of arithmetic speakers

API for a raw year serving CM missions. The label camper at each donor
is the `Rigging.label` obtained by transporting one common ink h.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open EN Supply Rates Tori FieldSetup

variable {F : Type} [Field F] [NumberField F]

abbrev Lobby (S : FieldSetup F) (B : Backdrop) (W : WireSys B.N) (f : Face) (t : Tuner) :=
  S.Ink → Speaker S B W f t

variable {S : FieldSetup F} {B : Backdrop} {W V : WireSys B.N} {f : Face} {t : Tuner}
  {J I : Type}

def Lobby.Fires (L : Lobby S B W f t) (g : W.Spec V) (L' : Lobby S B V f t) : Prop :=
  ∀ h w off, g.sp ((L h).token w off) = (L' h).token w off

variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p}

abbrev Mission.center {n : l.Nest} (x : Mission W o l (fun _ => n.shape))
    (hn : n.Ready) (d : S.Dot) (A : Stave S.aux ℤ) : x.Seat f :=
  fun j s => n.pose hn ((x.terrain j).venue.tag s) A d

def Lobby.Works [VelocityKit.{0}] (L : Lobby S B W f t) (ban : Finset Nat.Primes)
    (M : S.Maple J) (r : l.Rigging J I) (i : I) (hr : r.nest.Ready)
    (x : Mission W o l (fun _ => r.nest.shape)) (D : ℝ) : Prop :=
  ∀ h, S.Writable ban h → ∀ A, (L h).Plays x (x.center hr (r.label M i h) A) D

end OAI.NumberTheory.Langlands.LatticeModifications

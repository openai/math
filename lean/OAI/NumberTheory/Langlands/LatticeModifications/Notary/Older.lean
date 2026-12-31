module

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Prism

/-!
# Shared peer verdict with no change to fastest badge

Variant of `Treaty.peer` for scoping hypotheses on common winners. Only
need to buy common winners at the **same** speed regime: extend original
word to use also color b, dictating all additional zooms by the zoom on
a fastest badge (retained fastest). Regime at the same filter, including
exact zooms inherited.

This is about one of the *inputs* to a peer comparison. Both peers
continue to put up screenings of a common broadcast.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary

open Supply Terrain

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {I : Type} {T : I → WireSys B.N}
  [GenericKit.{0}] [VelocityKit.{0}]

def Claim.OlderShares (p : Claim S T) (U : UFrame I)
    (z : I → Badge → ℕ) (A : Badges) (b : Col) (q : Claim S T) : Prop :=
  ∀ (C : Badges) w, C.slots = {b.1} → (∀ c ∈ C, c.exp < 1) →
    On U (insert b A.face) C w →
    A ⊆ C → C.face = insert b A.face → Aligned A z w →
    ∀ a ∈ A, Fastest U w C a → (∀ i c, c ∉ A → w i c = w i a) →
      ∃ x, p.run.Wins U p.limit w C x ∧ q.run.Wins U q.limit w C x

structure OlderDouble (D : Daylight S) (U : UFrame I)
    (z : I → Badge → ℕ) (A : Badges)
    (b : Col) (f : Face) {t : Tuner} (φ : ∀ i, Broadcast S B (T i) f t)
    (p q : Claim S T) : Prop where
  fst : p.Glow D U z A
  snd : q.Glow D U z A
  first : p.Vibrates U A b f φ
  second : q.Vibrates U A b f φ
  mask : p.fleck.blot.mask = q.fleck.blot.mask
  yaw : p.u = q.u
  shares : p.OlderShares U z A b q

structure OlderTreaty [Serre.Available.{0}] (D : Daylight S)
    (good : ∀ o : Outpost B, S.Scope o.p → Prop) : Prop where
  peer {I : Type} {U : UFrame I} {T : I → WireSys B.N}
    [∀ i, (T i).Attained] [∀ i, (T i).Independent]
    {z} {A} {b} {f : Face} {t : Tuner} {φ : ∀ i, Broadcast S B (T i) f t}
    {p q : Claim S T} :
    good p.o p.l → good q.o q.l → OlderDouble D U z A b f φ p q → p.Peer U z A q

end OAI.NumberTheory.Langlands.LatticeModifications.Notary

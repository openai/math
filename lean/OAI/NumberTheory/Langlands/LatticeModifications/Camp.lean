module

public import OAI.NumberTheory.Langlands.LatticeModifications.YearBooth
public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting

/-!
# Camps under the maples

Year-lag missions listening to lobby tokens.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.Filter Supply Tender

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] {B : Backdrop} {I : Type}

set_option autoImplicit false

structure Camp (S : FieldSetup F) (X : I → WireSys B.N) (J : Type) where
  o : Outpost B
  l : S.Scope o.p
  rig : l.Rigging J I
  ready : rig.nest.Ready
  run : Mission.Run X o l (fun _ => rig.nest.shape)
  limit : Terrain l (fun _ => rig.nest.shape)

namespace Camp

variable {S : FieldSetup F} {X Y : I → WireSys B.N} {J : Type}
  (p : Camp S X J) (U : UFrame I) (f : Face)

structure Fair : Prop where
  works : p.run.Works U
  climate : Terrain.Climate (p.run.during U) f p.run.site p.limit
  fits : Terrain.Fits f p.limit

structure Polar : Prop extends p.Fair U f where
  halo : ∀ j ∈ f.slots, p.rig.nest.Halo (p.limit.venue.tag j)
  sharp : ∀ᶠ i in U.f, Venue.Limit (p.run i).U f.slots
    (fun k => ((p.run i).terrain k).venue) p.limit.venue

variable [VelocityKit.{0}]
  (ban : Finset Nat.Primes) (M : S.Maple J)
  {t : Tuner}

variable {f}

def Hears (L : ∀ i, Lobby S B (X i) f t) : Prop :=
  ∃ D, ∀ᶠ i in U.f, (L i).Works ban M p.rig i p.ready (p.run i) D

structure Pitch {g : Face} {t : Tuner} {S : FieldSetup F}
    (good : ∀ o : Outpost B, S.Scope o.p → Prop)
    (p : Camp S X J) (U : UFrame I) (f : Face)
    (ban : Finset Nat.Primes) (M : S.Maple J)
    (L : ∀ i, Lobby S B (X i) g t) : Prop extends p.Polar U f where
  hears : p.Hears U ban M L
  sub : f ⊆ g
  welcome : good p.o p.l
  self : M.Shares ban U.f p.rig p.rig

/-- Raw calendar transfer criterion. -/
structure Guide (S : FieldSetup F) (B : Backdrop)
    (good : ∀ o : Outpost B, S.Scope o.p → Prop) : Prop where
  fills {I J : Type} {X : I → WireSys B.N} {p : Camp S X J}
      {U f ban M g t} {L : ∀ i, Lobby S B (X i) g t} :
    p.Pitch good U f ban M L → Rich (hike p.run) U f
  transfers {I J : Type} {X : I → WireSys B.N} {p q : Camp S X J}
      {U f ban M g t} {L : ∀ i, Lobby S B (X i) g t} :
    p.Pitch good U f ban M L → q.Pitch good U f ban M L →
    M.Shares ban U.f p.rig q.rig → M.Shares ban U.f q.rig p.rig →
    Refines (hike p.run) (hike q.run) U f

  ties {I J : Type} {X Y : I → WireSys B.N} {p : Camp S X J} {q : Camp S Y J}
      {U f ban M g t} {L : ∀ i, Lobby S B (X i) g t} {L' : ∀ i, Lobby S B (Y i) g t}
      (μ : ∀ i, (X i).Spec (Y i)) :
    f ⊆ g → good p.o p.l → good q.o q.l →
    p.Fair U f → q.Polar U f → p.Hears U ban M L → q.Hears U ban M L' →
    (∀ᶠ i in U.f, (L i).Fires (μ i) (L' i)) →
    M.Shares ban U.f p.rig q.rig → (∀ c ∈ f, p.limit.colors c = q.limit.colors c) →
    ∀ {A z}, Rate U f A z → ∀ x,
      Pass (hike p.run) U A z x →
      Pass (hike q.run) U A z (fun i => (μ i).sp (x i))

end Camp
end OAI.NumberTheory.Langlands.LatticeModifications

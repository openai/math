module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stool

/-!
# Staves at the camp

Variant of the camp arithmetic criteria supporting auxiliaries:
speakers in the lobby can be selected also by a stave.

Unary: the input here is still campaign-wide speakers playing at a
writable ink and all staves, but the speaker can vary with stave.
Dyadic: consequently the pairing of seats matches prescriptions with
a *common* stave.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cafe

open Supply _root_.Filter _root_.Topology FieldSetup Tori Tags.String MGL Tender

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

abbrev Lobby (S : FieldSetup F) (B : Backdrop) (W : WireSys B.N) (f : Face) (t : Tuner) :=
  S.Ink → Stave S.aux ℤ → Speaker S B W f t

variable {S : FieldSetup F} {B : Backdrop} {W V : WireSys B.N} {f : Face} {t : Tuner}
  {J I : Type}

def Lobby.Fires (L : Lobby S B W f t) (g : W.Spec V) (L' : Lobby S B V f t) : Prop :=
  ∀ h A w off, g.sp ((L h A).token w off) = (L' h A).token w off

/-- The old-style lobbies, speaker not responding to stave. -/
abbrev plain (L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lobby S B W f t) : Lobby S B W f t := fun h _ => L h

variable [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B} {l : S.Scope o.p}
  {X : I → WireSys B.N}

def Lobby.Works (L : Lobby S B W f t) (ban : Finset Nat.Primes)
    (M : S.Maple J) (r : l.Rigging J I) (i : I) (hr : r.nest.Ready)
    (x : Mission W o l (fun _ => r.nest.shape)) (D : ℝ) : Prop :=
  ∀ h, S.Writable ban h → ∀ A, (L h A).Plays x (x.center hr (r.label M i h) A) D

def Hears (p : Camp S X J) (U : UFrame I)
    (ban : Finset Nat.Primes) (M : S.Maple J) (L : ∀ i, Lobby S B (X i) f t) : Prop :=
  ∃ D, ∀ᶠ i in U.f, (L i).Works ban M p.rig i p.ready (p.run i) D

abbrev play (p : Camp S X J) (M : S.Maple J) (L : ∀ i, Lobby S B (X i) f t) (A : Stave S.aux ℤ) :=
  p.play M (fun i h => L i h A)

structure Pitch {g : Face} {t : Tuner} {S : FieldSetup F}
    (good : ∀ o : Outpost B, S.Scope o.p → Prop)
    (p : Camp S X J) (U : UFrame I) (f : Face)
    (ban : Finset Nat.Primes) (M : S.Maple J)
    (L : ∀ i, Lobby S B (X i) g t) : Prop extends p.Polar U f where
  hears : Hears p U ban M L
  sub : f ⊆ g
  welcome : good p.o p.l
  self : M.Shares ban U.f p.rig p.rig

/-- Raw calendar transfer criterion. -/
structure Guide (S : FieldSetup F) (B : Backdrop)
    (good : ∀ o : Outpost B, S.Scope o.p → Prop) : Prop where
  fills {I J : Type} {X : I → WireSys B.N} {p : Camp S X J}
      {U f ban M g t} {L : ∀ i, Lobby S B (X i) g t} :
    Pitch good p U f ban M L → Rich (hike p.run) U f
  transfers {I J : Type} {X : I → WireSys B.N} {p q : Camp S X J}
      {U f ban M g t} {L : ∀ i, Lobby S B (X i) g t} :
    Pitch good p U f ban M L → Pitch good q U f ban M L →
    M.Shares ban U.f p.rig q.rig → M.Shares ban U.f q.rig p.rig →
    Refines (hike p.run) (hike q.run) U f

  ties {I J : Type} {X Y : I → WireSys B.N} {p : Camp S X J} {q : Camp S Y J}
      {U f ban M g t} {L : ∀ i, Lobby S B (X i) g t} {L' : ∀ i, Lobby S B (Y i) g t}
      (μ : ∀ i, (X i).Spec (Y i)) :
    f ⊆ g → good p.o p.l → good q.o q.l →
    p.Fair U f → q.Polar U f → Hears p U ban M L → Hears q U ban M L' →
    (∀ᶠ i in U.f, (L i).Fires (μ i) (L' i)) →
    M.Shares ban U.f p.rig q.rig → (∀ c ∈ f, p.limit.colors c = q.limit.colors c) →
    ∀ {A z}, Rate U f A z → ∀ x,
      Pass (hike p.run) U A z x →
      Pass (hike q.run) U A z (fun i => (μ i).sp (x i))

structure Playhouse (S : FieldSetup F) (B : Backdrop)
    (good : ∀ o : Outpost B, S.Scope o.p → Prop) : Prop where
  carve {o : Outpost B} {l : S.Scope o.p} : good o l → ∀ d z r R A (n : l.Nest) (h : n.Ready), 0 < r →
    ∃ s : Stool l, s.Carved ∧ s.label = d ∧
      ∀ y, TagSynch r z y → s.Low n h A y R

  carved {I J : Type} {X : I → WireSys B.N} {p : Camp S X J}
      {U ban M f t} {L : ∀ i, Lobby S B (X i) f t} {s : I → Stool p.l} :
    good p.o p.l → Hears p U ban M L → (∀ᶠ i in U.f, (s i).Carved) →
    ∀ A, p.Seated U A s (play p M L A s)
  twinsAt {I J : Type} {X : I → WireSys B.N} {p q : Camp S X J}
      {U ban M f t} {L : ∀ i, Lobby S B (X i) f t} :
    good p.o p.l → good q.o q.l → Hears p U ban M L → Hears q U ban M L →
    M.Shares ban U.f q.rig p.rig →
    ∀ d z z' r R A A', (∀ i h, L i h A = L i h A') → 0 < r →
      ∃ (d' : S.Dot) (δ : I → Offset S.n F) (s : I → Stool p.l) (s' : I → Stool q.l)
          (φ : ∀ i, Broadcast S B (X i) f t),
        Tendsto δ U.f (𝓝 1) ∧ p.Seated U A s φ ∧ q.Seated U A' s' φ ∧
        ∀ᶠ i in U.f, (s i).label = d ∧ (s' i).label = (Offset.adel (δ i))⁻¹ • d' ∧
          (∀ y, TagSynch r z y → (s i).Low _ p.ready A y R) ∧
          ∀ y, TagSynch r z' y → (s' i).Low _ q.ready A' y R


variable {good : ∀ o : Outpost B, S.Scope o.p → Prop}

lemma Playhouse.twins (k : Playhouse S B good)
    {p q : Camp S X J} {U ban M} {L : ∀ i, Lobby S B (X i) f t} :
    good p.o p.l → good q.o q.l → Hears p U ban M L → Hears q U ban M L →
    M.Shares ban U.f q.rig p.rig →
    ∀ d z z' r R A, 0 < r →
      ∃ (d' : S.Dot) (δ : I → Offset S.n F) (s : I → Stool p.l) (s' : I → Stool q.l)
          (φ : ∀ i, Broadcast S B (X i) f t),
        Tendsto δ U.f (𝓝 1) ∧ p.Seated U A s φ ∧ q.Seated U A s' φ ∧
        ∀ᶠ i in U.f, (s i).label = d ∧ (s' i).label = (Offset.adel (δ i))⁻¹ • d' ∧
          (∀ y, TagSynch r z y → (s i).Low _ p.ready A y R) ∧
          ∀ y, TagSynch r z' y → (s' i).Low _ q.ready A y R :=
  fun gp gq hp hq share d z z' r R A => k.twinsAt gp gq hp hq share d z z' r R A A fun _ _ => rfl

lemma pitch {p : Camp S X J} {U ban M g} {L : ∀ i, _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lobby S B (X i) g t}
    (h : p.Pitch good U f ban M L) :
    Pitch good p U f ban M (fun i => plain (L i)) :=
  ⟨h.toPolar,h.hears,h.sub,h.welcome,h.self⟩

lemma Guide.plainGuide (k : Guide S B good) : Camp.Guide S B good where
  fills hp := k.fills (pitch hp)
  transfers hp hq := k.transfers (pitch hp) (pitch hq)
  ties {_ _ _ _ _ _ _ _ _ _ _ _ L L'} μ sub gp gq p' q' hp hq fires :=
    k.ties (L := fun i => plain (L i)) (L' := fun i => plain (L' i)) μ sub gp gq p' q' hp hq
      (fires.mono fun _ e h _ => e h)

lemma Playhouse.plainPlayhouse (k : Playhouse S B good) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Playhouse S B good where
  carve := k.carve
  carved {_ _ _ _ _ _ _ _ _ L _} g h := k.carved (L := fun i => plain (L i)) g h
  twins {_ _ _ _ _ _ _ _ _ _ L} gp gq hp hq share d z z' r R A A' :=
    k.twinsAt (L := fun i => plain (L i)) gp gq hp hq share d z z' r R A A' fun _ _ => rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cafe

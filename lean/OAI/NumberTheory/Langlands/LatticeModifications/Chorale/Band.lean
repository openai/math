module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Arena

/-!
# Local band receipts

A band request extends calibration requests with a finite set of slow-side
score cost probes. An
ascent certificate gives compatible tags and budget bills.

Uses raw split arrows into the star product (same arrows used for packed Test).

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open Filter Set
open scoped Topology

set_option autoImplicit false

open Crystal.Singer
open Depths (Killed)
open scoped Ac Classical

structure Hunt (S : Type) where
  s : S → ℝ
  pos : ∀ k, 0 < s k
  paid : Finset (S → ℝ)
  good : ∀ t ∈ paid, 0 ≤ t

structure Program (S : Type) extends Drill S where
  G : ℝ
  g_pos : 0 < G
  hunts : Finset (Hunt S)

def Program.mult {S : Type} [Fintype S] (P : Program S) (d : ℕ) :=
  levy d P.G ^ Fintype.card S

universe u
variable {I : Type u} {U : UFrame I}
  {n S : Type}

structure Band (U : UFrame I) (c : I → Ac.{0}) [∀ i, Abel (c i)] [∀ i, Measured (c i)]
    [Serre.Available.{u}] [∀ i, StarTensor (c i)] (n S : Type) where
  b : I → Tempo
  X : n → Voice U c S
  Y : n → Voice U c S
  Z : Voice U c S
  send : ∀ j i, Mor (Z.obj i) ((X j).obj i ⋆ₒ (Y j).obj i)

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [Serre.Available.{u}]

structure Coins (I : Type*) (n : Type) where
  g : I → ℝ
  x : n → I → ℝ
  y : n → I → ℝ
  z : I → ℝ

namespace Voice

variable (X : Voice U C S)

abbrev Tags (L : I → Type) := ∀ i, L i → Sb (X.obj i)

abbrev TagsAt (L : I → Type) (κ : Type) := ∀ i, L i → (κ → ℝ) → Sb (X.obj i)

variable [∀ i, TauDepth (C i)]

/-- Caps at score boxes. -/
structure Tiles {κ : Type} [Fintype κ] {L : I → Type}
    (b : I → Tempo) (ε : ℝ)
    (t : I → ℝ) (k : ∀ i, L i → ℝ) (p : Pitches L κ)
    (T : X.TagsAt L κ) : Prop where
  valid : ∀ᶠ i in U.f, ∀ l, Antitone (T i l) ∧ ∀ s, Killed (b i).H (T i l s).obj
  cap : ∀ B : Box κ, B.Valid → ∀ᶠ i in U.f, ∀ l,
    B.cap (T i l) ≤ t i * ((1+ε) * k i l * B.bill (p i l))

variable [Fintype S] {L : I → Type} [∀ i, Fintype (L i)]

structure Rapid (b : I → Tempo) (d : ℕ) (P : Program S) (g t : I → ℝ)
    (p : Pitches L S) (T : X.Tags L) : Prop where
  cal : X.Cal d P.toDrill g p
  valid : ∀ᶠ i in U.f, ∀ l, Killed (b i).H (T i l).obj
  cap : ∀ᶠ i in U.f, ∀ l, crown (T i l) ≤ t i * ((1+P.ε) * swell p P.G i l)
  reaches : X.Lift P.ε 0 (fun i => Finset.univ.sup fun l => tail (b i).y (T i l))

def batch (b : I → Tempo) (T : X.TagsAt L S) (F : ∀ i, Finset (L i)) (s : S → ℝ) :
    X.Raw :=
  fun i => (F i).sup fun l => tail (b i).x (T i l s)

structure Gentle (b : I → Tempo) (d : ℕ) (P : Program S) (g t : I → ℝ)
    (p : Pitches L S) (T : X.TagsAt L S) : Prop where
  cal : X.Cal d P.toDrill g p
  tiles : X.Tiles b P.ε t (fun _ _ => 1) p T
  debt : ∃ v : X.Raw, X.sound.sub v = X.cues.base ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in U.f, ∀ l,
      gap (tail ((b i).x + (b i).w) (T i l 0)) (v i) ≤ δ * (t i * (b i).w)
  select : ∀ h ∈ P.hunts, ∀ c : ∀ i, L i → ℝ, (∀ i l, 0 ≤ c i l) →
    ∃ F : ∀ i, Finset (L i),
      X.Lift P.ε h.s (X.batch b T F h.s) ∧
      (∀ s ∈ h.paid, X.Dock s (X.batch b T F s)) ∧
      ∀ᶠ i in U.f,
        t i * ∑ l ∈ F i, c i l ≤
          X.unit i * (X.amount * g i) * ((1+P.ε) * weight d h.s) * ∑ l, c i l

variable [Fintype n]

structure Chorus (b : I → Tempo) (P : Program S) (t : I → ℝ)
    (p : Pitches L S) (q : n → Pitches L S) (T : X.TagsAt L (n × S)) : Prop where
  tiles : X.Tiles b P.ε t (swell p P.G) (voices q) T
  lands : X.Dock 0 (fun i => Finset.univ.sup fun l => T i l 0)

end Voice

namespace Band

open CategoryTheory.Langlands

variable [∀ i, StarTensor (C i)] [Fintype n] [Fintype S]
  (H : Band U C n S)

def Rates (d : ℕ) (P : Program S) (c : Coins I n) :=
  ∀ᶠ i in U.f,
    0 < c.g i ∧
    0 < c.z i ∧
    c.z i = H.Z.unit i * (H.Z.amount * c.g i) * P.mult d ∧
    ∀ j, 0 < c.x j i ∧ 0 < c.y j i ∧
      c.z i = c.x j i * c.y j i ∧
      c.x j i = (H.X j).unit i * ((H.X j).amount * c.g i) * P.mult d

variable [∀ i, TauDepth (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)] [∀ i, WindowTensor (C i)]

def Sings (d : ℕ) (P : Program S) (c : Coins I n) (m : ℝ) :=
  H.Rates d P c ∧
    ∃ R : Roll I, R.Count U c.g m ∧
      ∃ (p : Pitches R.L S) (q : n → Pitches R.L S)
        (x : ∀ j, (H.X j).Tags R.L)
        (y : ∀ j, (H.Y j).TagsAt R.L S)
        (z : H.Z.TagsAt R.L (n × S)),
        (∀ j, (H.X j).Rapid H.b d P c.g (c.x j) p (x j)) ∧
        (∀ j, (H.Y j).Gentle H.b d P c.g (c.y j) (q j) (y j)) ∧
        H.Z.Chorus H.b P c.z p q z ∧
        ∀ j, ∀ᶠ i in U.f, ∀ l s, (H.send j i).push (z i l (row j s)) =
          diamond (H.b i).H (x j i l) (y j i l s)

end Band
end OAI.NumberTheory.Langlands.LatticeModifications.Chorale

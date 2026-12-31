module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.API
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Spool

/-!
# A pilot for Sweep decks

Interface for building the deck. One needs Handy low readings of the
whole word (cold), and cheap high readings of dithered digits (hot).
With a compatibility condition on the getters and a phase implication
across lenses, the thermal argument gives an enabled deck.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep

open Analysis.Langlands
open Logic.Langlands.Pulse ArithmeticGeometry.Langlands.Pack Real Veil

section
variable {K : Type}

/-- Phase and port data on panes. -/
structure Pilot (L : Mill) (a : Pad K) [NeZero a.radix] where
  C : Climate L.S
  Core : Alphabet
  lo : ∀ b : Band, Pixel (b.shape L.D .low)
  hi : ∀ b : Band, Pixel (b.shape L.D .high)
  v : ∀ b, (lo b).pane → Port (Word a) Core
  f : ∀ b, (Fin a.digits → K) → (hi b).pane → Phase a Core

variable {L : Mill} {a : Pad K} [NeZero a.radix] (w : Pilot L a)

/-- Pilot's deck with Seed and Row coordinates. -/
def Pilot.deck : Deck L a where
  A := Label a w.Core
  x b k := (w.lo b).paint L.F (fun i => low w.C (w.v b i) k)
  y b θ := (w.hi b).paint L.F (fun j => high w.C (w.f b θ j))

/-- Low input reading on Core. -/
def Pilot.hide (b : Band) :=
  (w.lo b).paint L.F (fun i => w.C.tag (w.v b i) (-temp a))

end

/-- Pilot specifications. -/
structure Steers {K : Type} [NormedField K] [Scope] [Clock]
    (T : ∀ [Tick], ℝ) (phase : PhaseBase K) (s : Seq K)
    {L : ∀ [Tick], Mill} {a : ∀ [Tick], Pad K} [∀ [Tick], NeZero a.radix]
    (w : ∀ [Tick], Pilot L a) : Prop extends Ground T s L where
  test : Tested uf (fun x => @T ⟨x⟩) (fun x => @a ⟨x⟩)
  limit : PowerGap fuel (glim T).exp
  climate : Often w.C.Valid
  get {b : ∀ [Tick], Band} (h : Docked (2*T) b) :
    Often (∀ i j, (w.v b i).get = (w.v b j).get)
  hide {b : ∀ [Tick], Band} (h : Docked (2*T) b) :
    Handy (w.hide b)
  ask {c : ∀ [Tick], Band} (h : Docked (2*T) c)
    {θ : ∀ [Tick], Fin a.digits → K} (hp : Often (a.permits θ)) :
    Cheap (w.deck.y c θ)
  forwards {b c : ∀ [Tick], Band} (hb : Docked (2*T) b) (hc : Docked (2*T) c)
    {p : ∀ [Tick], Nat.Primes} (hz : Often (p ∈ band (T/2) (2*T)))
    {θ : ∀ [Tick], Fin a.digits → K} (hp : Often (a.permits θ)) :
    Often (∀ i j, 0 < (shot .low p).area ((w.lo b).shape i) ((w.hi c).shape j) →
      Forwards (w.v b i) (w.f c θ j) phase (s p 1) θ)

/-- Pilot theorem. -/
class Helm : Prop where
  pilot {K : Type} [NormedField K] [Scope] [Clock]
    {T : ∀ [Tick], ℝ} {phase : PhaseBase K} {s : Seq K}
    {L : ∀ [Tick], Mill} {a : ∀ [Tick], Pad K} [∀ [Tick], NeZero a.radix]
    {w : ∀ [Tick], Pilot L a} (h : Steers T phase s w) :
    Enabled T phase s w.deck ∧
    ∀ {X : ℝ}, Often (log (Nat.card w.Core) + 2*a.depth ≤ X*a.size) →
      ∀ {N : ℕ} [NeZero N] {b : ∀ [Tick], Fin N → Band}, Dim T b w.deck → N ≤ 4*X

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep

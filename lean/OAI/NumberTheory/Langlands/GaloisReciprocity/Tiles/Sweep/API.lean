module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Range
public import OAI.ArithmeticGeometry.Langlands.Pack.Sweep

/-!
# Sweep geometry interface

Compare Paper 8 G13, and the similar propagation argument of Paper 7.
If a layered pad witnesses a sweep obstruction, we set clock rates
and lay out Sweep slots.
If we can cheaply sense the low shifts and high digits, pressure
yields a weak center for the initial low readings.

To derive a contradiction one also needs a lower bound: in the
shallow case simply by the full cooling tag.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep

open Analysis.Langlands ArithmeticGeometry.Langlands

open Logic.Langlands.Pulse Real

variable {K : Type} [NormedField K]

/-- Low state having revealed k layers, and high test for an array
of frequencies θ. -/
structure Deck (L : Mill) (a : Pack.Pad K) where
  A : Alphabet
  x : ∀ b : Band, ℕ → (L.slot .low b).Flag A
  y : ∀ b : Band, (Fin a.digits → K) → (L.slot .high b).Flag A

/-- Reading implication (the digit to reveal is k). -/
def Reads (a : Pack.Pad K) (phase : Pack.PhaseBase K) (scalar : K)
    (θ : Fin a.digits → K) (k : ℕ) : Prop :=
  ∃ h, a.reads phase scalar θ ⟨k,h⟩

section
variable [Scope] [Clock]

/-- Affordable placements for Sweep. -/
structure Ground (T : ∀ [Tick], ℝ) (s : Pack.Seq K)
    (L : ∀ [Tick], Mill) : Prop where
  works : Often L.Works
  threshold : Often (L.threshold ≤ T/2)
  good : Often (∀ p ∈ Pack.band (T/2) (2*T),
    L.K.good p ∧ (s p 1 ≠ 0 → L.K.frob p ∈ L.D.H))
  bench {b : ∀ [Tick], Band} (h : Docked (2*T) b) :
    Bench L .low b ∧ Bench L .high b

/-- Readings are affordable throughout this patch and
have the desired lens tests. -/
structure Enabled (T : ∀ [Tick], ℝ) (phase : Pack.PhaseBase K) (s : Pack.Seq K)
    {L : ∀ [Tick], Mill} {a : ∀ [Tick], Pack.Pad K}
    (d : ∀ [Tick], Deck L a) : Prop extends Ground T s L where
  low {b : ∀ [Tick], Band} (h : Docked (2*T) b)
    {k : ∀ [Tick], ℕ} (hk : Often (k ≤ a.layers)) : Cheap (d.x b k)
  high {c : ∀ [Tick], Band} (h : Docked (2*T) c)
    {θ : ∀ [Tick], Fin a.digits → K} (hp : Often (a.permits θ)) : Cheap (d.y c θ)
  clear {b : ∀ [Tick], Band} (h : Docked (2*T) b) :
    Hazy (d.x b a.layers) 0
  crossing {b c : ∀ [Tick], Band} (hb : Docked (2*T) b) (hc : Docked (2*T) c)
    {p : ∀ [Tick], Nat.Primes} (hz : Often (p ∈ Pack.band (T/2) (2*T)))
    (ha : Often (0 < (shot .low p).area (b.shape L.D .low) (c.shape L.D .high)))
    {k : ∀ [Tick], ℕ} (hk : Often (k ≤ a.layers))
    {θ : ∀ [Tick], Fin a.digits → K} (hp : Often (a.permits θ)) :
    ink (-1/(a.layers:ℝ)) ≤ ink (hit (shot .low p) (d.x b k) (d.y c θ)) ∧
    (Often (a.stops phase (s p 1) θ k) →
      0 ≤ ink (hit (shot .low p) (d.x b k) (d.y c θ))) ∧
    (Often (Reads a phase (s p 1) θ k) →
      Hazy ((L.F.left (shot .low p) _ (c.shape L.D .high)).flag (d.x b (k+1)))
        ((L.F.left (shot .low p) _ _).flag (d.x b k) +
          (L.F.right (shot .low p) _ _).flag (d.y c θ)))

/-- Recipe for a layer profile k, on low slots b of unit mass. -/
def Deck.recipe [Tick] {L : Mill} {a : Pack.Pad K}
    (d : Deck L a) {N : ℕ} [NeZero N] (b : Fin N → Band)
    (k : Fin N → ℕ) : Recipe L d.A where
  side := .low
  m := 1
  groups := Fin N × Groups
  modes := Unit
  band i := (b i.1.1).cell (i.1.2, i.2)
  x i := d.x _ (k i.1.1.1)

/-- On the slots b the initial readings have a weak center. -/
def Dim (T : ∀ [Tick], ℝ) {N : ℕ} [NeZero N] (b : ∀ [Tick], Fin N → Band)
    {L : ∀ [Tick], Mill} {a : ∀ [Tick], Pack.Pad K} (d : ∀ [Tick], Deck L a) : Prop :=
  (∀ i : ∀ [Tick], Fin N, Docked (2*T) (b i)) ∧
  Recipe.Ready (d.recipe b 0) ∧
  ∃ z : ∀ [Tick], L.F.board.Flag d.A, Steam (d.recipe b 0) z ∧
    dot z z ≤ uf.std (4/(N:ℝ))

end

/-- Sweep obstruction theorem. In non-single mode the user
can specify an additional scale to be moderate at the chosen rate
(e.g. the mesh depth, in the shallow case). -/
class API : Prop where
  obstruction {K : Type} [NormedField K] [Scope]
    {T : ∀ [Tick], ℝ} {a : ∀ [Tick], Pack.Pad K}
    {phase : Pack.PhaseBase K} {s : Pack.Seq K} {single : Prop} {N : ℕ} [NeZero N]
    (h : Pack.Tested uf (fun x => @T ⟨x⟩) (fun x => @a ⟨x⟩))
    (g : Pack.Sweep single uf (fun x => @T ⟨x⟩) phase s N (fun x => @a ⟨x⟩))
    {extra : HR} (m : Subpower (glim T).exp extra) :
    ∃ (_ : Clock) (b : ∀ [Tick], Fin N → Band),
      Moderate base (glim (fun [Tick] => (a.layers:ℝ))) ∧ PowerGap fuel (glim T).exp ∧
      (¬ single → Moderate rate extra ∧ Moderate rate (glim T)) ∧
      ∀ {L : ∀ [Tick], Mill} (d : ∀ [Tick], Deck L a), Enabled T phase s d → Dim T b d

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep

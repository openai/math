module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Reed

/-!
# Asymptotic frame receipts

* Each X sticker is a reed tag, unscored, calibrated at gap G.
* Y stickers: played at scores in slot axes.
* Z stickers: played at scores in (split,slot) axes.
* `Fast`, `Slow`, `Whole` are one-sided rank and cap receipts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open scoped BigOperators Classical
open Filter
open scoped Ac

universe u

variable {I : Type u} {L : I → Type}

abbrev Pitches (L : I → Type) (S : Type) := (i : I) → L i → S → Pitch

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  (U : UFrame I) (b : I → Tempo)

structure Envelope {κ : Type} [Fintype κ] (r : (i : I) → Bow (C i) (L i) κ)
    (p : Pitches L κ) (k : (i : I) → L i → ℝ) : Prop where
  valid : ∀ᶠ i in U.f, (r i).Valid (b i).H
  cells {B : Box κ} (hB : B.Valid) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ l, B.cap ((r i).tag l) / (r i).unit ≤ k i l * B.bill (p i l) + ε

variable [∀ i, Fintype (L i)] {S : Type} [Fintype S]

def Tempered (d : ℕ) (p : Pitches L S) :=
  ∃ t, Tremolo U d t p ∧ t.volume = 1

def swell (p : Pitches L S) (G : ℝ) (i : I) (l : L i) :=
  ∏ k, (Real.exp G * (p i l k).atGap G)

structure Fast (d : ℕ) (p : Pitches L S) (G : ℝ)
    (r : (i : I) → Reed (C i) (L i)) (x : ℝ) : Prop where
  tempered : Tempered U d p
  valid : ∀ᶠ i in U.f, (r i).Valid (b i).H
  cap (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ l, crown ((r i).tag l) / (r i).unit ≤ swell p G i l + ε
  debt : Fits U (fun i => (r i).usable (b i).w ((b i).y + (b i).w)) 0
  reaches : Fits U (fun _ => 1-x)
    (fun i => levy d G ^ Fintype.card S * (r i).usable (b i).w (b i).y)

structure Slow (d : ℕ) (p : Pitches L S) (r : (i : I) → Bow (C i) (L i) S)
    (y : ℝ) : Prop where
  envelope : Envelope U b r p (fun _ _ => 1)
  debt : Fits U (fun i => (r i).refrain.loose (b i).w ((b i).x + (b i).w)) 0
  reaches : ∃ t a : Tune S, Tremolo U d t p ∧ t.volume = 1 ∧ a.below t ∧
    a.volume = 1-y ∧
    ∀ {P}, (∀ s ∈ P, 0 ≤ s) → ∀ {s}, (∀ k, 0 < s k) →
      Fits U (fun _ => a.raise P s)
        (fun i => weight d s * (𝔼 l, (r i).solo (b i).w (b i).x P s l))

variable {n : Type} [Fintype n]

def voices (p : n → Pitches L S) : Pitches L (n × S) :=
  fun i l e => p e.1 i l e.2

structure Whole (d : ℕ) (p : Pitches L S) (q : n → Pitches L S) (G R : ℝ)
    (r : (i : I) → Bow (C i) (L i) (n × S)) (z : ℝ) : Prop where
  envelope : Envelope U b r (voices q) (swell p G)
  debt : Fits U (fun i => (r i).refrain.usable (b i).w (b i).w) 0
  gives : Fits U
    (fun i => levy d G ^ Fintype.card S * (r i).refrain.usable (b i).w 0)
    (fun _ => R * (1-z))

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

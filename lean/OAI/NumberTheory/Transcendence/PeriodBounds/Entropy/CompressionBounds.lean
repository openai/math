module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Compression.Pack
public import OAI.NumberTheory.Transcendence.Schanuel.Compression.BlockCode

/-!
# Raw compression specification for clear and jointly clear readings

Formulation borrows predicates of Compression.Block and Compression.Match, without importing all the proofs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Repertoire

open OAI.NumberTheory.Transcendence.Schanuel.Compression (Scale Word words width_word)
open Compression OAI.NumberTheory.Transcendence.MixedTate.Interpolation Filter Topology
open scoped Alphabet

variable [Digit] {ι : Type} {S : Scale ι} {X Y Z : Type} [Alphabet X]

abbrev Cards (S : Scale ι) (X : Type) := ∀ i, Cut (Word X (S.length i))

def Slow (S : Scale ι) (a : ι → ℝ) : Prop :=
  Tendsto (fun i => a i / S.length i) S.base (𝓝 0)

omit [Digit] [Alphabet X] in
def report {W : Type} (μ : Law W) (u : W → Y) (z : W → Z) (x : W) : ℝ :=
  -Real.log (((μ.cond u (u x)).map z).weight (z x))

structure Clear (P : Cards S X) (u : X → Y) : Prop where
  rate : Tendsto (fun i => width (P i).K / S.length i) S.base (𝓝 (shannon u))
  recovery : ∃ d : ∀ i, (P i).K → Word Y (S.length i),
    Tendsto (fun i => (unif _).prob
      (fun x => d i ((P i).key x) ≠ words u (S.length i) x)) S.base (𝓝 0)

/-- Reading certificate: D has an exact nested subpartition representing u,
itself a small adjustment of the prescribed P. -/
def Marginal (D P : Cards S X) (u : X → Y) : Prop :=
  ∃ σ : ∀ i, Equiv.Perm (Word X (S.length i)),
    Clear (fun i => (P i).pre (σ i)) u ∧
    (∀ i, Refines (D i).key ((P i).key ∘ σ i)) ∧
    Tendsto (fun i => (unif _).prob (fun x => σ i x ≠ x)) S.base (𝓝 0)

/-- A certificate for recovering u, while packing by (extra signal w, word of u).
`Packed`: for each signal color, there are fewer than a cell's worth of
elements with that color that aren't in pure cells.
-/
def Filed {Ω : ι → Type} (D : Cards S X) (u : X → Y)
    (w : ∀ i, Word X (S.length i) → Ω i) : Prop :=
  Clear D u ∧
  (∀ i, (D i).Packed (w i ⊔ᵣ words u (S.length i))) ∧
  Tendsto (fun i => (D i).error (w i ⊔ᵣ words u (S.length i))) S.base (𝓝 0) ∧
  Slow S (fun i => (unif _).avg (report (unif _) (words u (S.length i)) (w i))) ∧
  (shannon u = width X → ∀ i, D i = Cut.all _) ∧
  ∃ a : ι → ℝ,
    Slow S a ∧ Tendsto a S.base atTop ∧
    Tendsto (fun i => (unif _).prob (fun x =>
      a i < |info (words u (S.length i)) x - S.length i * shannon u|)) S.base (𝓝 0) ∧
    Tendsto (fun i => (unif _).prob (fun x =>
      a i < report (unif _) (words u (S.length i)) (w i) x)) S.base (𝓝 0) ∧
    (shannon u < width X →
      Tendsto (fun i => width (D i).K - (S.length i * shannon u + 2 * a i)) S.base atTop)

/-- Statistical readings, raw lexical part; extras in the thermal part. -/
structure CompressionTheory (S : Scale ι) (X : Type) [Alphabet X] : Prop where
  solo {Y : Type} (u : X → Y) :
    ∃ D : Cards S X, Filed D u (fun _ _ => ())
  overhead {Y : Type} (u : X → Y) (P : Cards S X) (h : Clear P u) :
    Slow S (fun i => (unif _).CE (words u (S.length i)) (P i).key) ∧
    Slow S (fun i => (unif _).CE (P i).key (words u (S.length i))) ∧
    ∀ i,
      (unif _).CE (P i).key (words u (S.length i)) =
        width (P i).K - S.length i * shannon u +
          (unif _).CE (words u (S.length i)) (P i).key
  nested {Y Z : Type} (u : X → Y) (v : X → Z) (P Q : Cards S X)
      (p : Clear P u) (q : Clear Q v) :
    ∃ D : Cards S X, Filed D (u ⊔ᵣ v) (fun i => (P i).key ⊔ᵣ (Q i).key) ∧
      Marginal D P u ∧ Marginal D Q v
  count {W Y : Type} [Alphabet W] (u : W → Y) (r : ℝ) :
    ((u '' {x | info u x ≤ r}).ncard : ℝ) ≤ Real.exp r
  count_report {W Y Z : Type} [Alphabet W] (u : W → Y) (w : W → Z)
      (y : Y) (r : ℝ) :
    ((w '' {x | u x = y ∧ report (unif W) u w x ≤ r}).ncard : ℝ) ≤ Real.exp r

omit [Digit] in
def Lists : Prop :=
  ∀ [Digit] {ι : Type} (S : Scale ι) (X : Type) [Alphabet X], CompressionTheory S X

end OAI.NumberTheory.Transcendence.PeriodBounds.Repertoire

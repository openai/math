module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplatePresentations


@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice Filter Topology Screen
open GHZ (Bin Tile)

variable {ι : Type} {m : ValuedScale ι}

abbrev Tiles (X : Safe m) := ∀ i, Tile (X i)

/-- One literal template, canonical Track + literal tiles. -/
inductive RealizesTiles {Y : Safe m} : Track Y → Tiles Y → Prop
  | single (h : Y.Warm) {g b t} (s : Swatch Y g b t) :
      RealizesTiles (pennant Y g b t) s.tile
  | product {X : Safe m} (h : X.Warm) {n} {d : Deck X Y n} {p}
      (x : d.Pick p)
      (s : ∀ j, Swatch X d.g ((p.pos x.plan).b j) ((p.pos x.plan).t j)) :
      RealizesTiles x.track (sheets (p.pos x.plan) (fun i => (x.axis i).symm) s)

-- Just Booth parameters; keeping literal tiles without having to first
-- install Track proofs.
structure BoundedTilePair {Y : Safe m} (p q : Tiles Y) where
  bin : ∀ i, Bin (p i).gen.portLayout (q i).gen.portLayout
  rad : Cap m.U (fun i => (bin i).dst.rad / m.step i)
  sites : Cap m.U (fun i => (bin i).dst.sites.card)

variable [OperatorBounds]

/-- With changing embeddings **or** literal local entries (identity
voyage). Warm/cold applicable even completely separately (e.g.,
purely local Fourier choices). -/
structure Gleams (C : PriceSystem ι) (b : ColdModel C.mood)
    {Y : Safe C.mood} (x y : Track Y) {p q : Tiles Y}
    (a : BoundedTilePair p q) (s : ℝ) : Prop where
  warm (σ : ι → (ℂ →+* ℂ)) :
    Tendsto (fun i => bid (voyage (σ i) (p i)) (voyage (σ i) (q i)) (a.bin i) s (C.wheel i))
      C.U (𝓝 (call ((live C).view x) ((live C).view y) s))
  cold (σ : (Σ i, b.J i) → (ℂ →+* ℂ)) :
    Tendsto (fun i : (Σ i, b.J i) =>
        bid (voyage (σ i) (p i.1)) (voyage (σ i) (q i.1)) (a.bin i.1) s (b.C.wheel i))
      b.U (𝓝 (call (b.screen.view x) (b.screen.view y) s))
  score {v R σ} (melts : b.Melts v R σ) (hp : ∀ i, InMat R (p i).gen.mat)
      (hq : ∀ i, InMat R (q i).gen.mat) :
    Tendsto (fun i => (a.bin i).ice (p i) (q i) s v (b.side i))
      C.U (𝓝 (call (b.screen.view x) (b.screen.view y) s))

structure JointTileLimits : Prop where
  gleams [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} (bg : Pairing C b v) (lace : Laced b.C)
      {Y : Safe C.mood} {x y : Track Y} {p q} (hx : RealizesTiles x p) (hy : RealizesTiles y q) :
    Nonempty (BoundedTilePair p q) ∧ ∀ (a : BoundedTilePair p q) (s : ℝ), Gleams C b x y a s

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

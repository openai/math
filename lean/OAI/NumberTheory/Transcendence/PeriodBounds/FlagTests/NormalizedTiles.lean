module

public import OAI.NumberTheory.Transcendence.Shared.Rank
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Switches

/-!
# Normalized tile interface

`Shines f p` means that `p` keeps the normalization (volumes and
coefficient norms) under conjugation for valuations that allow at
least the same widths as f. Cf. Conjecture.Template.Tile.Gem.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice
open GHZ (Tile)

def AsWide (f g : ValuationType) : Prop := ∀ n : ℕ, g.Allows n → f.Allows n

lemma AsWide.refl (f) : AsWide f f := fun _ => id
lemma AsWide.trans {f g h} (x : AsWide f g) (y : AsWide g h) : AsWide f h :=
  fun n => x n ∘ y n

variable {X : Type} [Fintype X]

lemma surj_map {Y : Type} [Fintype Y] {M : Matrix X Y ℂ} (h : Surj M) (σ : ℂ →+* ℂ) :
    Surj (M.map σ) := (Matrix.surjective_mulVec_map_iff ..).mpr h

@[implicit_reducible]
def voyage (σ : ℂ →+* ℂ) (p : Tile X) : Tile X where
  gen := {
    portLayout := p.gen.portLayout
    mat := p.gen.mat.map σ
    surj := surj_map p.gen.surj σ }
  pay := p.pay

@[simp] lemma voyage_id (p : Tile X) : voyage (.id _) p = p := rfl

structure TileNormBounds (f : ValuationType) (p : Tile X) : Prop where
  eu : eu (vec p.gen.mat) ^ 2 = Fintype.card X
  integral (g : ValuationType) (h : AsWide g f) (k : g ≠ .arch) (x i) :
    g.v (p.gen.mat x i) ≤ 1
  vol (o : Wheel) (h : AsWide o.fire f) : o.vol p.gen + p.pay = 0

def Shines (f : ValuationType) (p : Tile X) : Prop := ∀ σ, TileNormBounds f (voyage σ p)

/-- A rational shining tile. -/
structure Gleam (f : ValuationType) (p : Tile X) : Prop extends TileNormBounds f p where
  rat : InMat ⊥ p.gen.mat

def Track.NormalizedTrack {ι : Type} {m : ValuedScale ι} {Y : Safe m} (x : Track Y) : Prop :=
  ∀ i, Gleam m.fire (x.tile i)

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

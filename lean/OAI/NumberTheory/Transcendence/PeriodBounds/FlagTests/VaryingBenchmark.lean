module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Pairing

/-!
# Clouds with varying benchmark

For *Arithmetic estimates*, if interpreting A prices as even allowing a
different benchmark H at each B. Also sharpenings to model
scope: can take inner ultrafilters with only the actual volume
convergence conditions on only the chosen hub side, not necessarily
all high-probability conditions for all events.

Variants (suffix V) adapt the corresponding FlagTests concepts,
typically with the benchmark and coefficient field now indexed by B.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice ShiftedLattice OAI.Analysis
open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score Filter Topology
open GHZ (Bin Tile)

variable {ι : Type}

namespace ColdModel

variable {m : ValuedScale ι}

/-- Inner limits recover deterministic scored cold volumes for
single-site scores. -/
def VaryingPriceConvergence (b : ColdModel m) (v : ι → Profile)
    (R : ι → Subfield ℂ) (σ : (Σ i, b.J i) → (ℂ →+* ℂ)) : Prop :=
  ∀ (i : ι) {X : Type} [Fintype X] [Nonempty X]
    (g : Gen X) (_hg : InMat (R i) g.mat)
    (s : g.portLayout.port → ℝ) (_hs : IsScore g.portLayout.net s)
    (_local : ∃ y, g.portLayout.net.At y s),
    Tendsto (fun j =>
        ((voyage (σ ⟨i,j⟩) ⟨g,0⟩).gen.thaw (b.t ⟨i,j⟩) s).vol (b.bell ⟨i,j⟩ (b.side i)))
      (b.inner i) (𝓝 (g.coldVolume (v i) (b.side i) s))

structure RealizesProfiles (b : ColdModel m) (v : ι → Profile) : Prop where
  tight (i) : (v i).Tight
  conic (i) : Conic (v i)
  melts : b.VaryingPriceConvergence v (fun _ => ⊥) (fun _ => .id _)

end ColdModel

structure PairingV (C : PriceSystem ι) (b : ColdModel C.mood) (v : ι → Profile) : Prop
    extends b.RealizesProfiles v where
  side : b.side = C.side
  skirt : ∀ᶠ i in C.U, Skirt (v i) ⊥ (.id _) (C.wheel i)
  armed : C.fire.Armed

structure VaryingThermalComparison (C : PriceSystem ι) where
  v : ι → Profile
  tight (i) : (v i).Tight
  R : ι → Subfield ℂ
  σ : ι → (ℂ →+* ℂ)
  lands {x} (i : ι) : x ∈ R i → σ i x ∈ C.K
  skirt : ∀ᶠ i in C.U, Skirt (v i) (R i) (σ i) (C.wheel i)
  b : ColdModel C.mood
  τ : (Σ i, b.J i) → (ℂ →+* ℂ)
  melts : b.VaryingPriceConvergence v R τ
  side : b.side = C.side

namespace VaryingThermalComparison
variable {C : PriceSystem ι} (P : VaryingThermalComparison C)

structure Sail (X : Safe C.mood) where
  data : Track X
  field (i) : InMat (P.R i) (data.tile i).gen.mat
  shines (i) : Shines C.fire (data.tile i)

variable {X : Safe C.mood} {P}
namespace Sail

@[implicit_reducible]
def hot (x : P.Sail X) : Track X where
  tile i := voyage (P.σ i) (x.data.tile i)
  rad := x.data.rad
  sites := x.data.sites
  field i k j := P.lands i (x.field i k j)

def warm (x : P.Sail X) : Ground C X := x.hot.lat C

abbrev cold (x : P.Sail X) := P.b.showAt P.τ x.data

end Sail

/-- Includes identification of raw calls with limits of finite
switch volumes (trim sense: in particular, equality to a finite
real means tends-to that real). For cold we also give identification
with deterministic scored volumes. -/
structure Shadow [Hot] (x y : P.Sail X) : Prop where
  vol_warm : vol x.warm = 0
  vol_cold : vol x.cold = 0
  warm (a : Booth x.data y.data) (s : ℝ) :
    call x.warm y.warm s =
      trim C.ultra (fun i => bid (x.hot.tile i) (y.hot.tile i) (a.bin i) s (C.wheel i))
  cold (a : Booth x.data y.data) (s : ℝ) :
    call x.cold y.cold s =
      trim P.b.U (fun p =>
        bid (voyage (P.τ p) (x.data.tile p.1)) (voyage (P.τ p) (y.data.tile p.1))
          (a.bin p.1) s (P.b.C.wheel p))
  scored (a : Booth x.data y.data) (s : ℝ) :
    call x.cold y.cold s =
      trim P.b.U (fun p => a.ice (P.v p.1) p.1 (C.side p.1) s)
  dominate (s r : ℝ) :
    call x.cold y.cold s ≤ liftH r → call x.warm y.warm s ≤ liftH r
  persist : x.cold = y.cold → x.warm = y.warm
  frame :
    Same (zeroPt P.b.C _) x.cold → Same (zeroPt C X) x.warm
  contract (h k c d) :
    dist (⟨x.warm,h⟩ : Room C X) ⟨y.warm,k⟩ ≤
      dist (⟨x.cold,c⟩ : Room P.b.C (P.b.row X)) ⟨y.cold,d⟩

end VaryingThermalComparison

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

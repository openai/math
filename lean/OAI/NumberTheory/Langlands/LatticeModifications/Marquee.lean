module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeshSwitch
public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.Lot

/-!
# Marquee: upper mesh estimate interface

Paper 4, `rates:upper`. Cube coordinates are already scaled by
`ArchGrid.scale`. Quote is `m.tail * exp (-s)` on a leaf,
`t.quota m s` on a (possibly pruned) chip.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Filter Real Mesh
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}

section

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {Leg : Type} [Fintype Leg] {c : ClockData Leg}

/-- Upper and continuity estimates, given calibration and gentle motion.
The cover counts a cube-worth of samples **approximately**, with the error
per sample in generic gap. No restriction on the number of samples.
-/
structure Vox.Marquee (D : Vox R p C) (h : Chassis c) (x : Chip) (m : Micro)
    (q : Gears) (ε δ : ℝ) : Prop where
  leaf {z Z : Fin h.g → ℝ} {l : m.Leaf} {T U : h.Songs p m l} :
    ‖z - Z‖ ≤ δ → Caliber x (D.vibe T) (D.vibe U) →
    Gentle x z Z (D.vibe T) (D.vibe U) → ∀ s,
    gap (D.leaf x T s) (D.leaf x U s) ≤ ε * (m.tail * exp (-s))
  chip (t : TrimBits) {z Z : Fin h.g → ℝ} {T U : ∀ l, h.Songs p m l} :
    ‖z - Z‖ ≤ δ →
    (∀ l ∈ t.leaves m, Caliber x (D.vibe (T l)) (D.vibe (U l))) →
    (∀ l ∈ t.leaves m, Gentle x z Z (D.vibe (T l)) (D.vibe (U l))) → ∀ s,
    gap (D.chip x t T s) (D.chip x t U s) ≤ ε * t.quota m s
  coverLeaf {ℓ : ℝ} {ι : Type} {z : ι → Fin h.g → ℝ} {l : m.Leaf}
      {T : ι → h.Songs p m l} :
    ArchGrid.Side m ℓ → (∀ i, ‖z i‖ ≤ ArchGrid.scale q x m * ℓ / 2) →
    (∀ i j, Caliber x (D.vibe (T i)) (D.vibe (T j))) →
    (∀ i j, Gentle x (z i) (z j) (D.vibe (T i)) (D.vibe (T j))) →
    ∀ s, ∃ a,
      rk a ≤ (1+ε) * ArchGrid.factor q x m ℓ * (m.tail * exp (-s)) ∧
      ∀ i, gap (D.leaf x (T i) s) a ≤ ε * (m.tail * exp (-s))
  coverChip (t : TrimBits) {ℓ : ℝ} {ι : Type} {z : ι → Fin h.g → ℝ}
      {T : ι → ∀ l, h.Songs p m l} :
    ArchGrid.Side m ℓ → (∀ i, ‖z i‖ ≤ ArchGrid.scale q x m * ℓ / 2) →
    (∀ i j, ∀ l ∈ t.leaves m, Caliber x (D.vibe (T i l)) (D.vibe (T j l))) →
    (∀ i j, ∀ l ∈ t.leaves m,
      Gentle x (z i) (z j) (D.vibe (T i l)) (D.vibe (T j l))) →
    ∀ s, ∃ a,
      rk a ≤ (1+ε) * ArchGrid.factor q x m ℓ * t.quota m s ∧
      ∀ i, gap (D.chip x t (T i) s) a ≤ ε * t.quota m s

end

def Fleet.Marquee (f : Fleet R p) : Prop :=
  ∀ {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    (h : Chassis c) (x : Chip) (ε : ℝ), 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ m in comap Micro.M atTop,
      ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
          [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
        f.has D → D.Marquee h x m (f.gears h) ε δ

end OAI.NumberTheory.Langlands.LatticeModifications

module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchLaw
public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Vox.Merchant

/-!
# Combined archimedean and oscillator mesh estimates

* `Shade`: upper-continuity bounds on archimedean cubes.
* `Light`: lower bound for purely archimedean lists (no oscillators).
* `Flash`: lower bound with oscillators, taken to market.
* `Shutters`: uniform package for one fleet.

We evaluate songs (not sites) and do not restrict to a particular
construction of song families. Mark comparisons needed about the
trajectories are hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Mesh ArchGrid Filter Real

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  (f : Fleet R p)
  {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (x : Chip)

namespace Fleet

open CategoryTheory.Langlands

structure ListOK (m : Micro) (ℓ μ k : ℝ) : Prop where
  mem (i : ListIdx (f.gears S.chassis) x m ℓ μ) :
    sample (f.gears S.chassis) x m ℓ μ (S.chartAt x.style) S.chart i ∈ (S.chartAt x.style).cube ℓ
  card :
    Fintype.card (ListIdx (f.gears S.chassis) x m ℓ μ) ≤ k * factor (f.gears S.chassis) x m ℓ

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

structure Shade (m : Micro) (ℓ ε δ : ℝ) (D : Vox R p C) : Prop where
  coverChip (t : TrimBits) {A : Type} (g : A → _)
    (T : A → ∀ l, S.chassis.Songs p m l)
    (hm : ∀ i, g i ∈ (S.chartAt x.style).cube ℓ)
    (hp : ∀ i j l, l ∈ t.leaves m → RealPair S x ℓ (g i) (g j) (T i l) (T j l))
    (s : ℝ) :
    ∃ cap, rk cap ≤ (1+ε) * factor (f.gears S.chassis) x m ℓ * t.quota m s ∧
      ∀ i, gap (D.chip x t (T i) s) cap ≤ ε * t.quota m s
  coverLeaf {l : m.Leaf} {A : Type} (g : A → _)
    (T : A → S.chassis.Songs p m l)
    (hp : ∀ i j, RealPair S x ℓ (g i) (g j) (T i) (T j))
    (s : ℝ) :
    ∃ cap, rk cap ≤ (1+ε) * factor (f.gears S.chassis) x m ℓ * (m.tail * exp (-s)) ∧
      ∀ i, gap (D.leaf x (T i) s) cap ≤ ε * (m.tail * exp (-s))
  chip (t : TrimBits) {g h}
    {T U : ∀ l, S.chassis.Songs p m l}
    (hp : ∀ l ∈ t.leaves m, RealPair S x ℓ g h (T l) (U l))
    (hd : ‖coord (f.gears S.chassis) x m (S.chartAt x.style) g -
      coord (f.gears S.chassis) x m (S.chartAt x.style) h‖ ≤ δ)
    (s : ℝ) :
    gap (D.chip x t T s) (D.chip x t U s) ≤ ε * t.quota m s
  leaf {l : m.Leaf} {g h} {T U : S.chassis.Songs p m l}
    (hp : RealPair S x ℓ g h T U)
    (hd : ‖coord (f.gears S.chassis) x m (S.chartAt x.style) g -
      coord (f.gears S.chassis) x m (S.chartAt x.style) h‖ ≤ δ)
    (s : ℝ) :
    gap (D.leaf x T s) (D.leaf x U s) ≤ ε * (m.tail * exp (-s))
  quiet (hs : ℓ ≤ exp (-(m.lg ^ 7)))
    (t : TrimBits)
    {T U : ∀ l, S.chassis.Songs p m l}
    (ho : t.scan = true → T none = U none ∧
      ∀ r, (T none r).Sane ∧ (T none r).Bounded m.coarse)
    (hp : ∀ w, some w ∈ t.leaves m → ∃ g h,
      RealPair S x ℓ g h (T (some w)) (U (some w)))
    (s : ℝ) :
    gap (D.chip x t T s) (D.chip x t U s) ≤ ε * t.quota m s
  worker (hs : ℓ ≤ exp (-(m.lg ^ 7)))
    {w : m.Worker} {g h} {T U : S.chassis.Songs p m (some w)}
    (hp : RealPair S x ℓ g h T U) (s : ℝ) :
    gap (D.leaf x T s) (D.leaf x U s) ≤ ε * (m.tail * exp (-s))

structure Light (m : Micro) (ℓ ε μ B : ℝ) (D : Vox R p C) : Prop where
  chip (t : TrimBits) (ht : t.scan = true)
    (T : ListIdx (f.gears S.chassis) x m ℓ μ → ∀ l, S.chassis.Songs p m l)
    (hp : RealArray S x ℓ B (sample (f.gears S.chassis) x m ℓ μ (S.chartAt x.style) S.chart) (fun i => T i none))
    (hc : ∀ i l, l ∈ t.leaves m → ∀ r,
      (T i l r).Sane ∧ (T i l r).Bounded m.coarse)
    {s} (hs : |s| ≤ B) {H} (hH : 0 < H) :
    (1-ε) * factor (f.gears S.chassis) x m ℓ * t.quota m s * H ≤
      rk (⨆ i, genRed H (D.chip x t (T i) s))
  scanner
    (T : ListIdx (f.gears S.chassis) x m ℓ μ → S.chassis.Songs p m none)
    (hp : RealArray S x ℓ B (sample (f.gears S.chassis) x m ℓ μ (S.chartAt x.style) S.chart) T)
    (hc : ∀ i r, (T i r).Sane ∧ (T i r).Bounded m.coarse)
    {s} (hs : |s| ≤ B) {H} (hH : 0 < H) :
    (1-ε) * factor (f.gears S.chassis) x m ℓ * m.leafTail s * H ≤
      rk (⨆ i, genRed H (D.leaf x (T i) s))

def Flash (I : Type) [Fintype I] [DecidableEq I] (m : Micro) (ℓ ε μ a B : ℝ)
    (D : Vox R p C) : Prop :=
  ∀ {n : I → ℕ} (W : Switch S.chassis R D.geo m n),
    (∀ k, n k ≤ m.M ^ 3) → W.Good →
    ∃ b, W.Mount x b ∧
      ∀ {s}, |s| ≤ B → ∀ {u H}, Rates.SaleOK m u H s 0 b →
        ∀ r, ∃ d : D.Desk x u H s b r,
          ∀ T : ListIdx (f.gears S.chassis) x m ℓ μ × Index n → S.chassis.Songs p m none,
            RealArray S x ℓ B (fun i => sample (f.gears S.chassis) x m ℓ μ (S.chartAt x.style) S.chart i.1) T →
            (∀ i r, (T i r).Sane ∧ (T i r).Bounded m.coarse) →
            (∀ i, W.Fit x a i.2 (D.vibe (T i))) →
            d.Gains T ((1-ε) * factor (f.gears S.chassis) x m ℓ * oscFactor μ n * m.leafTail s)

structure Shutters : Prop where
  upper {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (hS : S.OkLie)
      (x : Chip) {ε} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ m in comap Micro.M atTop, ∀ {ℓ}, Wide x m ℓ →
      ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
          [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
          f.has D → f.Shade S x m ℓ ε δ D
  lower {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (hS : S.OkLie)
      (x : Chip) {ε} (hε : 0 < ε) :
    ∃ μ > 0, ∃ k > 0, ∀ {B}, 0 < B → ∀ᶠ m in comap Micro.M atTop,
      ∀ {ℓ}, Wide x m ℓ → f.ListOK S x m ℓ μ k ∧
        ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
          [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
          f.has D → f.Light S x m ℓ ε μ B D
  osc {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (hS : S.OkLie)
      (x : Chip) (I : Type) [Fintype I] [DecidableEq I] {ε} (hε : 0 < ε) :
    ∃ μ > 0, ∃ a ∈ Set.Ioo 0 μ, ∃ k > 0, ∀ {B}, 0 < B → ∀ᶠ m in comap Micro.M atTop,
      ∀ {ℓ}, Wide x m ℓ → f.ListOK S x m ℓ μ k ∧
        ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
          [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
          f.has D → f.Flash S x I m ℓ ε μ a B D

end Fleet

end OAI.NumberTheory.Langlands.LatticeModifications

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TapPrices

/-!
# Whole-register statistics

Supplement F.4 (2),(3): independently repeated statistics with
only output alphabet fixed.
As in MatchedTapLaws, recovered-statistic reading means any recovery
with vanishing probability of error. Credits also to D.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Filter Topology
open scoped Alphabet unitInterval

namespace Powder
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable [Digit] {F : ThermalInput} {X : Safe F.b.arch} {A Z : F.ι → Type}

abbrev Stat (X : Safe F.b.arch) (A : F.ι → Type) := ∀ i, X i → A i

section Finite

variable [∀ i, Alphabet (X i)]

def heat (s : Stat X A) : ℝ :=
  limUnder F.b.U fun i => shannon (s i) / F.B i

def Fine (s : Stat X A) : Prop :=
  Tendsto (fun i => Compression.loss (s i) (shannon (s i)) / F.B i) F.b.U (𝓝 0)

variable (X)

structure EntropyLimits : Prop where
  limits {A : F.ι → Type} (s : Stat X A) :
    Tendsto (fun i => shannon (s i) / F.B i) F.b.U (𝓝 (heat s)) ∧
      0 ≤ heat s ∧ heat s ≤ X.rate
  conditional {A Z : F.ι → Type} (s : Stat X A) (f : Stat X Z)
    (h : ∀ i, Refines (f i) (s i)) :
    Tendsto (fun i => (unif _).CE (f i) (s i) / F.B i)
      F.b.U (𝓝 (heat f - heat s)) ∧ 0 ≤ heat f - heat s
  dust {A : F.ι → Type} (s : Stat X A) : heat s = 0 → Fine s
  -- Independently repeated, fixed output alphabet.
  output (m : F.ι → ℕ) (L : Type) [Finite L] (z : Stat X (fun i => Fin (m i) → L))
    (p : ∀ i, Fin (m i) → Law L)
    (product : ∀ i, (unif _).map (z i) = Law.pi (p i)) :
    Fine z ∧ (∀ i, shannon (z i) = ∑ j, (p i j).ent) ∧
    ∀ (K : Type) (k : L → K) (i),
      (unif _).map (fun x j => k (z i x j)) = Law.pi (fun j => (p i j).map k)
  diff {L M : Type} (p : Law (L × M)) :
    p.ent - (p.map Prod.fst).ent = p.CE Prod.snd Prod.fst

end Finite

structure Split (X : Safe F.b.arch) where
  a : Safe F.b.arch
  b : Safe F.b.arch
  merge : ∀ i, a i × b i ≃ X i

def key (P : Split X) : Stat X (P.a ·) := fun i v => ((P.merge i).symm v).1

def Predicts (P : Split X) (s : Stat X A) : Prop :=
  ∃ d : ∀ i, P.a i → A i, Agree s (fun i v => d i (key P i v))

variable [InterpolationSystem] [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
local notation "Raw" => Dome F.C F.Bin

def reveal (P : Split X) (b l u : ℝ) : Raw X :=
  run (AdmissibleGate.perm P.merge) (bulb P.a b u ⊠ bulb P.b b l)

def transfer (P : Split X) (l u : ℝ) : Raw X :=
  run (AdmissibleGate.perm P.merge) (diagonalTap P.a l ⊠ diagonalTap P.b u)

variable (X) [∀ i, Alphabet (X i)]

structure RegisterSplitting : Prop where
  math : EntropyLimits X
  coordinates (P : Split X) :
    P.a.Warm ∧ P.b.Warm ∧ (∀ i, Alphabet (P.a i)) ∧ (∀ i, Alphabet (P.b i)) ∧
      P.a.rate + P.b.rate = X.rate
  coded {A : F.ι → Type} (s : Stat X A) (h : Fine s) :
    ∃ P : Split X, Predicts P s ∧ P.a.rate = heat s
  reveal {A : F.ι → Type} (s : Stat X A) (P : Split X) (p : Predicts P s)
    (b l u : ℝ) (h : b ≤ l) (k : l ≤ u) :
    Reads l u (Powder.reveal P b l u) s
  move {A : F.ι → Type} (s : Stat X A) (P : Split X) (p : Predicts P s) (l u : ℝ) :
    Shows l (transfer P l u) s ∧
    dist (diagonalTap X u) (transfer P l u) = √2 * |u-l| * √P.a.rate * F.unit 0
  refine_cut {A Z : F.ι → Type} (s : Stat X A) (f : Stat X Z)
    (hs : Fine s) (hf : Fine f) (h : ∀ i, Refines (f i) (s i))
    (P : Split X) (p : Predicts P s) :
    let r := min P.b.rate (heat f - heat s)
    ∃ Q : Split X, Predicts Q f ∧
      (∀ i, Refines (key Q i) (key P i)) ∧
      Q.a.rate = P.a.rate + r ∧
      (∀ b l u, b ≤ l → l ≤ u →
        dist (Powder.reveal P b l u) (Powder.reveal Q b l u) =
          (u-l) * √r * F.unit 0)
  with_key {Y : Safe F.b.arch} (y : Raw Y) (l u) (h : DigitWindows l y)
    {Z : F.ι → Type} (f : Stat X Z) (P : Split X) (p : Predicts P f)
    (d : ∀ i, (Y ◇ X) i → ℂ)
    (dep : ∀ i z v w, f i v = f i w → key P i v = key P i w → d i (z,v) = d i (z,w))
    (bd : Light (bend d)) :
    fare (y ⊠ transfer P l u) (bend d) ≤ peak (bend d) ∧
    fare (y ⊠ diagonalTap X u) (bend d) ≤ peak (bend d) +
      2 * (√2 * |u-l| * √P.a.rate * F.unit 0)
  ghost {Y : Safe F.b.arch} (y : Raw Y) (l u) (h : DigitWindows l y)
    {Z : F.ι → Type} (f : Stat X Z) (hf : Fine f)
    (d : ∀ i, (Y ◇ X) i → ℂ)
    (dep : ∀ i z v w, f i v = f i w → d i (z,v) = d i (z,w))
    (bd : Light (bend d)) :
    fare (y ⊠ diagonalTap X u) (bend d) ≤ peak (bend d) +
      2 * (√2 * |u-l| * √(heat f) * F.unit 0)
  label {Y : Safe F.b.arch} (w : Y.Warm) (x : Raw X) (l u : ℝ) (le : l ≤ u)
    {A Z : F.ι → Type} (s : Stat X A) (f : Stat X Z)
    (hs : Fine s) (hf : Fine f) (h : ∀ i, Refines (f i) (s i))
    (r : Reads l u x s)
    (d : ∀ i, (X ◇ Y) i → ℂ)
    (dep : ∀ i z v v', f i v = f i v' → d i (v,z) = d i (v',z))
    (bd : Light (bend d)) :
    fare (x ⊠ diagonalTap Y u) (bend d) ≤ peak (bend d) +
      2 * ((u-l) * √(heat f - heat s) * F.unit 0)

end Powder

def FinePrices : Prop :=
  ∀ [Digit] [InterpolationSystem] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (X : Safe F.b.arch) [∀ i, Alphabet (X i)], X.Warm → Powder.RegisterSplitting X

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts

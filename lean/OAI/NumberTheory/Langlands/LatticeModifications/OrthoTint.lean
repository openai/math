module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxCourt
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxTip

/-!
# Translating scores

A raw and a stationary (sold region) score-translation law on drum
capsules. P4 `box:simplex` and grid calibration.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Filter Real

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u}
variable {U : UFrame I} [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

namespace Drum

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

variable (d : Drum S I) (r : Station I l y) (D : ∀ i, Vox R p (C i))
  (q : Gears) (P : Reserve) (A : Badges) (t : d.Tape A)

/-- Scores increased by `s`. -/
abbrev dyed (s : Badge → ℝ) :=
  d.capsule (r.tip (-s)) D q P A t

variable (U) [Serre.Available.{u}]

local notation "cap" => d.capsule r D q P A t
local notation "color" => d.dyed r D q P A t

structure Tinting : Prop where
  mono (s s' : Badge → ℝ) (h : ∀ b ∈ A, s b ≤ s' b) (i x) :
    (color s').cut i x ≤ (color s).cut i x
  raw (n : ℕ) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ {ι : Type} [Fintype ι]
      (x : ι → r.poses A i) (_ : ∀ j, r.Court A n i (x j))
      (s : ι → Badge → ℝ) (_ : ∀ j, ∀ b ∈ A, |s j b| ≤ B)
      (g : Badge → ℝ) (_ : ∀ b ∈ A, |g b| ≤ B)
      (W : ℝ) {H : ℝ} (_ : 0 ≤ H) (h : ι → ℝ) (_ : ∀ j, h j ≤ H),
      let sale (s : ι → Badge → ℝ) : Sb (win W ((cap).bundle i)) :=
        Finset.univ.sup fun j => genTail W (h j) ((color (s j)).cut i (x j))
      |rk (sale (fun j => s j + g)) - exp (-(∑ b ∈ A, g b)) * rk (sale s)| ≤
        ε * H * Fintype.card ι * (cap).mass i
  rank {n : ℕ} {L : Set (Σ i, r.poses A i)}
      (hL : ∀ᶠ i in U.f, ∀ x, (⟨i,x⟩ : Σ i, r.poses A i) ∈ L → r.Court A n i x)
      {s s' : Badge → ℝ}
      {hs : (color s).Valid U} {hs' : (color s').Valid U}
      {v : Viewport U} {h : ℝ} {a : (color s).aerial.Pic v} {a' : (color s').aerial.Pic v}
      (ha : (color s).Sold hs v L h a) (ha' : (color s').Sold hs' v L h a') :
    rk a' = exp (∑ b ∈ A, (s b - s' b)) * rk a

end Drum

def Fleet.Tint [Serre.Available.{u}] (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type u} {U : UFrame I} [U.CI] {y : ℕ → S.QuakeShape}
    (r : Station I l y)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    (D : ∀ i, Vox R p (C i)), (∀ i, f.has (D i)) →
    ∀ (q : Gears) (P : Reserve) (A : Badges) (d : Drum S I) (t : d.Tape A),
      r.Valid U A → d.Good r U t →
      Drum.Tinting U d r D q P A t

end OAI.NumberTheory.Langlands.LatticeModifications

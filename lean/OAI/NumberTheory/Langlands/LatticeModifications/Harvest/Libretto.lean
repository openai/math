module

public import OAI.NumberTheory.Langlands.LatticeModifications.Era
public import OAI.NumberTheory.Langlands.LatticeModifications.Lower

/-!
# Harvesting joint trials

A `Score` records the desired exposure for each player;
the joint trials can share sites and additional conditions.
The criterion `Libretto` requires a family of trial lists
(possibly infinite). We cut each list down to a finite one,
and pass to a *common* packing era.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Harvest
open Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type}

structure Score (v : I → Venue l y) (Z : Finset ℕ) (M : Type*) (K : Type*) (L : K → Type*) where
  /-- Rectangular pressure at one stand; stage scale R, depth t, height h. -/
  D (k : K) : Stand v Z → ℝ → ℝ → ℝ → L k
  fee : K → M → ℝ
  hi (k : K) : L k
  dust (k : K) : L k
  ap : K → ℝ
  H : ℝ
  budget : ℝ
  /-- Optional requirements on each stand, given a season n. -/
  band : ℕ → Stand v Z → M → Prop

structure Manifest (v : I → Venue l y) (Z : Finset ℕ) (M : Type*) where
  R : ℝ
  ι : Type
  stand : ι → Stand v Z
  site : ι → M

namespace Score

variable {v : I → Venue l y} {Z : Finset ℕ} {M : Type*} {K : Type*} {L : K → Type*}
  [∀ k, Lattice (L k)] [∀ k, Ranked (L k)] [∀ k, Lowers (L k)]
  (s : Score v Z M K L)


structure Fit (ε : ℝ) (n : ℕ) (η : ℝ) (a : Manifest v Z M) : Prop where
  size : η⁻¹ ≤ a.R
  band i : s.band n (a.stand i) (a.site i)
  base i j : ‖((a.stand i).atSlot j).base‖ ≤ η * a.R
  area (f : Finset a.ι) :
    ∑ i ∈ f, (a.stand i).area ≤ (s.budget + ε) * a.R ^ Fintype.card (S.Pegboard Z)
  support (k t) : ε ≤ t → t ≤ 1 → ∀ i,
    s.D k (a.stand i) a.R t (s.H + s.fee k (a.site i)) ≤ s.hi k
  lag (k t) : ε ≤ t → t ≤ 1 → ∀ x,
    (∀ i, s.D k (a.stand i) a.R t
        (s.H + t*(s.ap k + ε) + s.fee k (a.site i)) ≤ x) →
    gap (lower ε (s.hi k)) (s.dust k ⊔ x) ≤ ε

def Libretto : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ n : ℕ, ∀ η : ℝ, 0 < η → ∃ a, s.Fit ε n η a

structure Sound : Prop where
  regular k :
    Tendsto (fun ε => gap (s.hi k) (lower ε (s.hi k))) (𝓝[>] 0) (𝓝 0)
  mono (n B m) : s.band n B m → ∀ k R t, 0 < R → 0 < t → Monotone (s.D k B R t)
  bound (k R t u) : 0 < R → 0 < t → ∃ x, ∀ n B m, s.band n B m →
    s.D k B R t (u + s.fee k m) ≤ x

end Score
end OAI.NumberTheory.Langlands.LatticeModifications.Harvest

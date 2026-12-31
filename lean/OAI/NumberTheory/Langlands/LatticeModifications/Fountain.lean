module

public import OAI.NumberTheory.Langlands.LatticeModifications.Realm
public import OAI.NumberTheory.Langlands.LatticeModifications.GeoBond
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Roster

/-! # Point coupons from ordinary crowns -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {g : Rise l Unit} {D : Diadem g}

def Wall.Basin.censusRank {R : Roster} {S : Shape R} {A : Setting R}
    (b : Basin A S) : ℝ → ℝ :=
  b.rank A.plaques.μ (fun J => R.Haar.real (J : Set R.JAll))

structure Rise.DyeRadius (g : Rise l Unit) (K : Set S.clock.Color) : Prop where
  compact : IsCompact K
  bold (t) : t ∈ K → ∀ i, S.clock.Bold p (g.y ()).order (S.clock.ink i t)


def Census.Fountain (c : Census) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} (g : Rise l Unit), g.Ordinary →
    ∃ rate : (g.shape g.base).Coast → Set S.clock.Color → ℝ,
      (∀ y K, 0 < rate y K) ∧
      ∀ {D : Diadem g} {k : Crown D}, c.accept k → (∃ z, D.Fits z) →
        ∀ {b : Basin D.A.D (g.shape g.base)}, b.Valid → b.Mild (D.A.depth/4) →
          ∀ {τ}, 0 < τ → (∀ i j, τ ≤ b.w i j) →
            ∃ (e : k.province.O.Fee), ∃ Z,
              GeoBond k.province.O Z b.cap (fun _ => b.censusRank) e ∧
              (∀ {K}, g.DyeRadius K → ∀ t ∈ K, ∀ i, ∀ y ∈ Set.Icc 0 (rate b.y K * τ),
                Z (S.clock.ink i t) y) ∧
              (∀ {z}, D.Fits z → ∀ x : (g.solo z).Pair, e (k.province.site _ x) =
                b.height (C := g.scene g.base z)
                  (Rise.strings g.base (fun _ => x)) (Rise.label (fun _ => x)))


lemma Rise.censusRank_zero (g : Rise l Unit)
    (b : Basin (l.setting Unit) (g.shape g.base)) (hne : S.clock.totalDim ≠ 0) :
    b.censusRank 0 = 0 := by
  have h : (g.shape g.base).dim ≠ 0 := by simpa [g.dim] using hne
  simp [Basin.censusRank,Basin.rank,zero_pow h]

lemma Wall.Basin.continuous_censusRank {R : Roster} {S : Shape R} {A : Setting R}
    (b : Basin A S) : Continuous b.censusRank := by
  unfold censusRank Basin.rank
  fun_prop

end OAI.NumberTheory.Langlands.LatticeModifications

module

public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.Twist.AV
public import OAI.NumberTheory.ShaAV.AG.CI.Basic
public import OAI.NumberTheory.ShaAV.Smooth.Basic
public import OAI.NumberTheory.ShaAV.Seed.Ram.Enlarge

@[expose] public section

namespace SAV.Trap
open OAI.NumberTheory.ShaFiniteness

/-- Properties of a local target. -/
structure Target (X : AV) {F : Amb} {d : X.Defined F}
    (T : Twist (X.auto d)) (n : ℕ) (V : Amb) [NumberField V]
    {p : Nat.Primes} (e : Pad p) (r C : ℕ) (h : Fin X.g → X → ℂ) : Prop where
  sections : ∀ j, h j ∈ X.sec n 1 ∧ Covariant T.actAll (V ⊔ padQ e) (h j) ∧
    ∀ x, X.fee n 1 (.fin e) (h j) x ≤ 1
  robust : ∀ f : Fin X.g → X → ℂ,
    (∀ j, f j ∈ X.sec n 1) →
    (∀ j, Covariant T.actAll V (f j)) →
    (∀ j x, X.fee n 1 (.fin e) (f j - h j) x ≤ (p.val : ℝ)⁻¹ ^ r) →
      X.Transverse (n ^ 2 * 1) (fun j => X.geo n 1 (f j)) ∧
      ∀ u ∈ zeros f, T.Smooth u → ∀ [NumberField (T.field V u)],
        localDiff (T.field V u) e ≤ localDiff V e + C

class Theory : Prop where
  trap (X : AV) [X.Standard] {F : Amb} [NumberField F] (d : X.Defined F) :
    ∃ C r : ℕ, ∀ n : ℕ, 2 ≤ n →
      ∀ T : Twist (X.auto d), T.Killed n →
      ∀ (V : Amb) [NumberField V], F ≤ V →
      ∀ p, ResidueWide V p (n ^ C) →
      ∀ e : Pad p, ∃ h, Target X T n V e r C h

end SAV.Trap

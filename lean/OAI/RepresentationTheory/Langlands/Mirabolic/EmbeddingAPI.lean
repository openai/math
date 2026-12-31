module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Compact
public import OAI.NumberTheory.Langlands.HaarDefs

/-!
# Mirabolic embedding and pairing API
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands

open MGL BZ _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

def WhSmall (ψ : AddCharacter K) (π : SmRep (MGL n K)) : Prop :=
  ∀ L M : wh ψ π, L ≠ 0 → ∃ c : ℂ, M = c • L

variable [LocalFld K] [IsUltrametricDist K]
variable {π : SmRep (MGL (n+1) K)} {ψ : AddCharacter K}

/-- Lift compact Whittaker functions. -/
structure Lifts (L : wh ψ π) (j : Test ψ n →ₗ[ℂ] π) : Prop where
  /-- Restricting the associated Whittaker function returns the original function. -/
  eval_wh (f : Test ψ n) (g : MGL n K) :
    whFn L (j f) (embedUL (Nat.le_succ n) g) = eval g f
  equiv (g : MGL n K) (f : Test ψ n) :
    j ((Test ψ n).ρ g f) = π.ρ (embedUL (Nat.le_succ n) g) (j f)
  column (x : Fin n → K) (f : Test ψ n) :
    ∃ f' : Test ψ n, j f' = π.ρ (column x) (j f) ∧
      ∀ g, eval g f' = ψ (lastRow g ⬝ᵥ x) * eval g f

lemma Lifts.injective {L : wh ψ π} {j} (h : Lifts L j) : Function.Injective j :=
  fun _ _ e => test_ext fun g => by rw [← h.eval_wh, ← h.eval_wh, e]

variable {τ : SmRep (MGL (n+1) K)}

/-- Integral formula on compact layer of either side. -/
def PairFormula [MeasurableSpace K]
    (L : wh ψ π) (M : wh ψ⁻¹ τ) (B : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ)
    (ν : Measure (MGL n K)) (c : ℂ) : Prop :=
  ∀ v w,
    ((∃ j, Lifts L j ∧ ∃ f, j f = v) ∨ (∃ j, Lifts M j ∧ ∃ f, j f = w)) →
    let F := fun g =>
      whFn L v (embedUL (Nat.le_succ n) g) * whFn M w (embedUL (Nat.le_succ n) g)
    Integrable F ν ∧ B v w = c * ∫ g, F g ∂ν

class EmbeddingTheory : Prop where
  exists_test {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (ψ : AddCharacter K) {n : ℕ} (g : MGL n K) :
    ∃ f : Test ψ n, eval g f = 1
  lift {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n : ℕ} {π : SmRep (MGL (n+1) K)} {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (L : wh ψ π) (hL : L ≠ 0) :
    ∃ j, Lifts L j
  surjective {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n : ℕ} {π : SmRep (MGL (n+1) K)} {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (hc : Cuspidal π) (hw : WhSmall ψ π) {L : wh ψ π} {j} :
    Lifts L j → Function.Surjective j
  formula {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] {n : ℕ}
    {π τ : SmRep (MGL (n+1) K)} {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (hπ : WhSmall ψ π) (hτ : WhSmall ψ⁻¹ τ)
    {L : wh ψ π} (hL : L ≠ 0) {M : wh ψ⁻¹ τ} (hM : M ≠ 0)
    {dn : Measure (unip n K)} [dn.IsHaarMeasure]
    {dg ν : Measure (MGL n K)} [dg.IsHaarMeasure]
    (hq : IsQHaar (unip n K).subtype dn dg ν)
    (B : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ)
    (hb : ∀ p ∈ mirab (n+1) K, ∀ v w, B (π.ρ p v) (τ.ρ p w) = B v w)
    (hsep : ∀ v, (∀ w, B v w = 0) → v = 0) :
    ∃ c ≠ 0, PairFormula L M B ν c

end OAI.RepresentationTheory.Langlands.Mirabolic

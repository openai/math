module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConclusionDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoSpec
public import OAI.NumberTheory.Transcendence.Torsion.ZHat

/-! # Adelic image: computation over the original base

Component field and coset representatives. For original base field K,
we ask to compute F, the field cut out by the geometric components of
the algebraic monodromy group, and representatives for
`Γ_K / Γ_F` (thus exactly one per component). We use `X.componentField`
as identified in `RSys.ComponentComparison`. The algorithm should compute
coherently with all requested precisions for Galois action and matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Effective

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

structure Representatives (K : IntermediateField ℚ ℂ) where
  d : ℕ
  σ : Fin d → GK K

def Representatives.LeftTransversal (r : Representatives K)
    (F : IntermediateField ℚ ℂ) : Prop :=
  ∀ τ : GK K, ∃! i, ((r.σ i)⁻¹ * τ).val ∈ GK F

/-- Compute a finite adele: return a positive integer denominator
and give the resulting integral adele by its reductions to all finite levels. -/
def digits (x : (p : Nat.Primes) → ℚ_[p]) : ETask :=
  SOME (a : ℕ) (z : ZHat), getE a ∧ₑ
    ensureE (0 < a ∧ ∀ p, a * x p = z p)
      (INPUT k, ALL [NeZero k], getE (ZHat.mod k z))

def Representatives.data [ERep n] (r : Representatives K) (X : Sys K n) : ETask :=
  getE r.d ∧ₑ INPUT i : Fin r.d,
    (INPUT x : qbar, getE ((r.σ i).val x)) ∧ₑ
    (INPUT j, digits fun p => glEntries (X.rhoAdic p (r.σ i)) j)

def componentsTask [ERep n] (X : Sys K n) : ETask :=
  nfData X.componentField ∧ₑ SOME r : Representatives K,
    ensureE (r.LeftTransversal X.componentField) (r.data X)

def componentsData : SysData := fun _ _ _ _ _ _ X => componentsTask X

lemma Representatives.hits_once [NumberField K] (X : Sys K n)
    (h : X.ComparisonResults) (r : Representatives K)
    (hr : r.LeftTransversal X.componentField)
    (p : Nat.Primes) {g} (hg : g ∈ X.group) :
    ∃! i, X.rho p (r.σ i) ∈ X.componentOf g := by
  obtain ⟨τ, hτ⟩ := h.components.hits_component hg p
  have inv_mul (σ : GK K) :
      X.rho p (σ⁻¹ * τ) = (X.rho p σ)⁻¹ * X.rho p τ := by
    exact (h.etale.rhoHom p).map_mul _ _ |>.trans
      (congrArg (· * _) (_root_.map_inv (h.etale.rhoHom p) σ))
  rw [h.components.component hg] at hτ ⊢
  simp only [Set.mem_ofPred] at hτ ⊢
  refine (existsUnique_congr ?_).mp (hr τ)
  intro i
  rw [← h.components.kernel p, inv_mul]
  exact ⟨fun hi ↦ by simpa [← mul_assoc] using
      (X.mt RI.hod).mul_mem hτ ((X.mt RI.hod).inv_mem hi),
    fun hi ↦ by simpa [← mul_assoc] using
      (X.mt RI.hod).mul_mem ((X.mt RI.hod).inv_mem hi) hτ⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.FiniteOrbits
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFrame

/-!
# Typical marks

Backing for Dispatch. Local constancy through any finite
family (cf. the odd zeta formalization); marking a basis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open MarkedSystems Matrix

variable {Z : Hall}

lemma local_family {I : Type} [Finite I] {α : I → Type}
    (f : ∀ i, Z.Anchor → α i)
    (hf : ∀ i, IsLocallyConstant (f i))
    {β : Type} (g : Z.Anchor → β)
    (h : ∀ p q, (∀ i, f i p = f i q) → g p = g q) :
    IsLocallyConstant g := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_
  filter_upwards [Filter.eventually_all.mpr fun i =>
    (IsLocallyConstant.iff_eventually_eq _).mp (hf i) p] with q e
  exact h _ _ e

variable {n : Type} [DecidableEq n] [Fintype n]

lemma local_mod [Digit] (f : Z.Anchor →* GL n ℤ_[Digit.val]) (hf : Continuous f)
    (m : ℕ) :
    IsLocallyConstant ((ArithmeticSystem.toDigitRing m).comp f) :=
  (ArithmeticSystem.locallyConstant_toSpool m).comp_continuous hf

section
variable {G : Type} [Group G] [Finite G] (f : Z.Anchor →* G) (hf : IsLocallyConstant f)

/-- Mark a basis: translate indexed by the acting element. -/
def badge : Dart Z :=
  Dart.orbit ((MulAction.toPermHom G G).comp f) (hf.comp (MulAction.toPermHom G G)) 1

/-- Letters in this marking. -/
def imageActionEquiv : (badge f hf).I ≃ f.range where
  toFun i := ⟨i.val, by
    obtain ⟨p,e⟩ := i.prop
    exact ⟨p, (mul_one (f p)).symm.trans e⟩⟩
  invFun i := ⟨i.val, by
    obtain ⟨p,e⟩ := i.prop
    exact ⟨p,(mul_one (f p)).trans e⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma badge_act (p : Z.Anchor) (i : (badge f hf).I) :
    (imageActionEquiv f hf ((badge f hf).act p i) : G) = f p * imageActionEquiv f hf i := rfl
end

def reductionImageAction [Digit] (f : Z.Anchor →* GL n ℤ_[Digit.val]) (hf : Continuous f)
    (m : ℕ) : Dart Z :=
  badge _ (local_mod f hf m)

/-- The basis detects transport, and the row transport is
right multiplication by the inverse. Here g : source → target
and a the prescribed translation. -/
lemma basis_row {R : Type} [CommRing R] (g a b : GL n R)
    (h : g*b = a*b) (r : n → R) (v : n → R) :
    g = a ∧ (r ᵥ* a⁻¹.val) ⬝ᵥ (g.val *ᵥ v) = r ⬝ᵥ v := by
  cases mul_right_cancel h
  refine ⟨rfl, ?_⟩
  rw [dotProduct_mulVec, vecMul_vecMul, Units.inv_mul, vecMul_one]

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

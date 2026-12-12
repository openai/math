module

public import OAI.NumberTheory.Transcendence.Tensor.Dual.Spec
public import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual.TorusInterpolation

/-! # Interpolating from roots of unity -/

variable {K I : Type}

abbrev Poly (K : Type) := MvPolynomial K ℤ

open MvPolynomial

/-- The complex specializations we test. -/
def Torus (φ : Poly K →+* ℂ) : Prop :=
  ∀ k, ‖φ (X k)‖ = 1

/-- Recover entries over K. -/
def specialize (K : Type) [CommRing K] : Poly K →+* K :=
  eval₂Hom (Int.castRingHom K) id

theorem specialize_X [CommRing K] (k : K) : specialize K (X k) = k := by
  simp [specialize]

variable {Price : (I → ℂ) → ℝ → Prop} {B p q : ℝ}

def ProbeOK (Price : (I → ℂ) → ℝ → Prop) (B p : ℝ)
    (a : I → Poly K) : Prop :=
  ∀ φ : Poly K →+* ℂ, Torus φ →
    (∀ i, ‖φ (a i)‖ ≤ (2:ℝ)^B) ∧ Price (φ ∘ a) p

theorem ProbeOK.atom {a : I → Poly K} (h : ProbeOK Price B p a)
    (x : K → qbar) (hx : ∀ k, IsOfFinOrder (x k)) :
    Atom Price B p (eval₂Hom (Int.castRingHom qbar) x ∘ a) := by
  let f := eval₂Hom (Int.castRingHom qbar) x
  have torus (σ : qbar →+* ℂ) : Torus (σ.comp f) := by
    intro k
    simpa [f] using (σ.toMonoidHom.isOfFinOrder (hx k)).norm_eq_one
  refine ⟨?_, fun σ => (h _ (torus σ)).1, fun σ => (h _ (torus σ)).2⟩
  intro i
  change IsIntegral ℤ (f (a i))
  induction a i using MvPolynomial.induction_on with
  | C z => simpa [f] using! (isIntegral_intCast (B := qbar) z)
  | add _ _ i j => rw [map_add]; exact i.add j
  | mul_X _ k i =>
      rw [map_mul]
      exact i.mul (by simpa [f] using! isIntegral_root (hx k))

theorem interpolate [Finite I] [CommRing K]
    {n : ℕ} {f : (Fin n → I) → ℤ} {θ : ℝ}
    (h : ∀ a b, Atom Price B p a → Atom Price B q b → PairVanishes f θ a b)
    {a b : I → Poly K} (ha : ProbeOK Price B p a) (hb : ProbeOK Price B q b) :
    PairVanishes f θ (specialize K ∘ a) (specialize K ∘ b) := by
  suffices PairVanishes f θ a b from this.map _
  exact PairVanishes.of_roots_map (Int.castRingHom qbar) Int.cast_injective
    (fun x hx => h _ _ (ha.atom x hx) (hb.atom x hx))

end OAI.NumberTheory.Transcendence.Tensor.Dual.TorusInterpolation

module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Recipe
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerProof
public import OAI.NumberTheory.Transcendence.Modularity.EC.TateCurve
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.GoodProof
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Twist
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Bounded
import OAI.NumberTheory.Transcendence.Modularity.Switch.Residual

/-!
# Local Galois traces give Euler pairs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Arith Arith.Local

def PairTheory : Prop :=
  ∀ (E : EC ℚ) {p q : Nat.Primes} (b : E.Frame p), q ≠ p → (p.val = 2 ∨ p.val = 5) →
    Recipe.Fits ((E.rho b).tr ∘ loc q) ((pair E.1 q).1, (pair E.1 q).2)

variable (T : FiniteInput) [TateCurveTheory]
include T

lemma fits_localPair {p q : Nat.Primes} (hne : q ≠ p) (hp : p.val = 2 ∨ p.val = 5)
    (E : EC ℚ_[q]) :
    Recipe.Fits (q := q) (E.trTate p) ((localPair ℤ_[q] E.1).1, (localPair ℤ_[q] E.1).2) := by
  have hm := isModel ℤ_[q] E.1
  obtain ⟨v,hv⟩ := hm.iso
  let e : Equation q := ⟨model ℤ_[q] E.1, by rw [← hv]; infer_instance⟩
  let σ : e.generic.Iso E := ⟨v, coe_injective hv⟩
  rw [← show e.t p = E.trTate p from funext (σ.trTate_eq p)]
  rcases le_or_gt ‖e.generic.j‖ 1 with h|h
  · exact Equation.fits_bounded T e hm.eco h hne hp
  · exact Equation.fits_unbounded e hm.eco h hne

theorem assemblyStepPair (G : GoodTheory) : PairTheory := by
  intro E p q b hne hp
  let F := E.map (algebraMap ℚ ℚ_[q])
  rw [show (E.rho b).tr ∘ loc q = F.trTate p from funext (G.trace_loc b)]
  exact fits_localPair T hne hp F

end OAI.NumberTheory.Transcendence.Modularity.EC

module

public import OAI.NumberTheory.Transcendence.Drive.Defs
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Qualitative de Rham stability, drive version

This is the analogue of D needed for the second paper; also used for
qualitative results related to papers 3, 4. It holds for the drive comparison
matrix directly. This interface is deliberately independent of motives,
algebraic groups, Hodge theory and of specific constructions of drives.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix MvPolynomial

/-- Right stability of algebraic relations of the comparison matrix.
No extension of the field is necessary; one can use *any* absolute Galois
element. (Allows any prime and any embedding of the p-adics.) -/
def DQual : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [DecidableEq ι] [Fintype ι]
    (V : Drive.Vertex K ι),
  V.Ready False → Continuous V.gal →
  ∀ f : MvPolynomial (ι × ι) K,
    aeval (fun i => V.P.val i.1 i.2) f = 0 →
  ∀ (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) (σ : GK K),
    aeval (fun i =>
      (V.P * GeneralLinearGroup.map (e.comp (ZHat.proj p)) (V.gal σ)).val i.1 i.2) f = 0

theorem DQual.rat (d : DQual) {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type}
    [DecidableEq ι] [Fintype ι] (V : Drive.Vertex K ι)
    (h : V.Ready False) (hc : Continuous V.gal)
    (f : MvPolynomial (ι × ι) ℚ) (hf : aeval (fun i => V.P.val i.1 i.2) f = 0)
    (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) (σ : GK K) :
    aeval (fun i =>
      (V.P * GeneralLinearGroup.map (e.comp (ZHat.proj p)) (V.gal σ)).val i.1 i.2) f = 0 := by
  rw [← aeval_map_algebraMap K] at hf ⊢
  exact d V h hc _ hf p e σ

end OAI.NumberTheory.Transcendence.LoopD

module

public import OAI.NumberTheory.Langlands.HaveRowPoisson.RowPoissonAPI
import OAI.NumberTheory.Langlands.AdeleDomain
import OAI.NumberTheory.Langlands.TensorFourier
import OAI.NumberTheory.Langlands.PureRapid
import OAI.NumberTheory.Langlands.FourierChange
import OAI.NumberTheory.Langlands.AdelicScale
import OAI.NumberTheory.Langlands.MGL.Unimodular

/-!
# Row Poisson via tensor Poisson and Fourier change of variables
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open Adele Matrix

namespace IsPureSB

variable {n : ℕ} {f : (v : Place K) → (Fin n → v.Comp) → ℂ}

theorem precomp_row (hf : IsPureSB f) (g : MGL n (Adele K)) :
    IsPureSB (fun v x => f v (x ᵥ* (MGL.eval v g).val)) := by
  refine ⟨fun v => (hf.isLocalSB v).comp_vecMul_mgl _, ?_⟩
  have stable (h : MGL n (Adele K)) :
      ∀ᶠ v in cofinite, ∀ x : Fin n → v.Comp, (∀ i, x i ∈ v.ring) →
        ∀ i, (x ᵥ* (MGL.eval v h).val) i ∈ v.ring := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (h.val i j).eventually] with v hv x hx i
    simp only [vecMul, dotProduct, MGL.val_eval_apply]
    exact v.ring.sum_mem fun j _ => v.ring.mul_mem (hx j) (hv j i)
  filter_upwards [hf.standard, stable g, stable g⁻¹] with v he hp hm
  funext x
  have e : (∀ i, (x ᵥ* (MGL.eval v g).val) i ∈ v.ring) ↔ ∀ i, x i ∈ v.ring :=
    ⟨fun h => by simpa [vecMul_vecMul] using hm _ h, hp _⟩
  classical
  simp [he, Set.indicator, e]

variable (f)

theorem tensor_precomp_row (g : MGL n (Adele K)) :
    tensor (fun v x => f v (x ᵥ* (MGL.eval v g).val)) =
      fun x => tensor f (x ᵥ* g.val) := by
  funext x
  refine tprod_congr fun v => congrArg (f v) (funext fun i => ?_)
  change _ = eval v _
  simp only [vecMul, dotProduct, map_sum, map_mul]; rfl

end IsPureSB

variable (K)

instance haveRowPoisson : HaveRowPoisson K where
  rapid h := h.rapid
  fourier hψ h := h.fourier hψ
  summable h g := by
    have hs := (h.precomp_row g).summable_diagonal
    rw [IsPureSB.tensor_precomp_row] at hs
    exact hs
  poisson {n} {f} {ψ} hψ h g := by
    have he := (h.precomp_row g).poisson_global hψ
    rw [IsPureSB.tensor_precomp_row] at he
    rw [he, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [AddCharacter.fourierGlobalVec, ψ.fourierVecWith_vecMul _ _ g,
      ← h.fourierGlobalVec hψ]
    rfl

end OAI.NumberTheory.Langlands

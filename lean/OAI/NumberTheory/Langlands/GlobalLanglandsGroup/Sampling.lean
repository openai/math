module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpectrumTransfer
import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
import OAI.NumberTheory.Langlands.GNS

/-!
# Sampling criteria
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open HilbRep MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

/-- For sampling it suffices to check the chosen models. -/
public lemma sampling_of_dual {p : (G → ℂ) → Prop}
    (h : ∀ σ : HilbDual G, σ.rep.Split →
      ∀ r : AutoRealization σ.rep, r.eval ≠ 0 → Samples p r) :
    Sampling p := by
  intro π hu hir hs r hr
  let σ := π.mkDual hu hir
  obtain ⟨e, he⟩ : σ.rep.IsIso π := (isIso_rep_mkDual hu hir).symm
  have hsplit : σ.rep.Split := by
    intro t
    refine ContinuousLinearMap.ext fun x => e.injective ?_
    rw [he, hs]
    rfl
  let T : σ.rep →L[ℂ] π := e.toContinuousLinearEquiv
  let f := aMap T he
  have hf : Function.Surjective f := by
    let U : π →L[ℂ] σ.rep := e.symm.toContinuousLinearEquiv
    intro v
    exact ⟨aMap U he.symm v, π.aVal_injective (e.apply_symm_apply _)⟩
  let r' : AutoRealization σ.rep :=
    { eval := r.eval.comp f.toLinearMap
      rational_eval := fun γ v => by
        change r.eval (aMap T he (σ.rep.aρ (rat γ) v)) = _
        erw [aMap_aρ, r.rational_eval]
        rfl
      bound := by
        obtain ⟨d, C, hC, hb⟩ := r.bound
        have hT : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun x => by
          change ‖e x‖ ≤ _
          rw [e.norm_map, one_mul]
        refine ⟨d, C, hC, fun m hm v hv =>
          (hb m hm _ (aMap_mem T he hv)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
        exact (aSemi_aMap_le T he d v).trans
          (mul_le_of_le_one_left (apply_nonneg _ _) hT) }
  have hn : r'.eval ≠ 0 := by
    intro hz
    refine hr (LinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := hf v
    exact DFunLike.congr_fun hz w
  obtain ⟨ι, hc, b, v, hv, hp⟩ := h σ hsplit r' hn
  refine ⟨ι, hc, ⟨e.symm.trans b.repr⟩, fun i => aMap T he (v i), fun i => ?_, fun i g => ?_⟩
  · exact congrArg e (hv i)
  · erw [← aMap_aρ]
    refine Eq.mpr (congrArg p (funext fun k => ?_)) (hp i g)
    erw [r.form_apply, ← aMap_aρ]
    rfl

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

module

public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.Tensor.Tariff.Realizes.PlaceRealization
import OAI.NumberTheory.Langlands.LocalFieldBase

/-!
# Tariffs over `Cp`
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Tensor

lemma cp_embedding (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (h : p = q) :
    ∃ f : Cp p →+* ℂ_[q], ∀ y, ‖y‖ = ‖f y‖ := by
  subst q
  let σ : QpBar p →ₐ[ℚ_[p]] ℂ_[p] := IsAlgClosed.lift
  have hσ := isometry_of_isAlgebraic σ
  obtain ⟨f,hf,_⟩ := exists_extend_isometry _ σ.toRingHom (Cp.denseRange p)
    (fun x => (hσ.norm_map_of_map_zero (map_zero _) x).trans (norm_algebraMap' ..).symm)
  exact ⟨f, fun y => (hf.norm_map_of_map_zero (map_zero _) y).symm⟩

def cpTariff (p : ℕ) [Fact p.Prime] (c : ℝ) (hc : 0 < c) : Tariff (Cp p) :=
  .finite (NormedField.toAbsoluteValue _) (fun x y => IsUltrametricDist.norm_add_le_max x y) c hc

lemma cpTariff_realizes {K : Type} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (c : ℝ) (hc : 0 < c)
    (w : FinPlace K) (hp : p = w.p) (f : K →+* Cp p)
    (hf : ∀ x, ‖f x‖ = w.toPlace.abv x) :
    (cpTariff p c hc).Realizes w f := by
  refine ⟨hf, fun v hv => ?_⟩
  cases Place.finite_inj.mp hv
  let : Fact w.p.val.Prime := ⟨w.p.property⟩
  exact cp_embedding _ _ hp

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar

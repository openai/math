module

public import OAI.NumberTheory.Langlands.HeightLocal
public import OAI.NumberTheory.Langlands.Tensor.Tariff.Realizes.PlaceRealization
public import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
import OAI.Analysis.Langlands.NormedFieldIsometries

/-! # Local field realizations -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands
open Tensor

variable {K : Type} [Field K] [NumberField K]

namespace Tensor.Tariff

/-- Nonarchimedean tariff on a normed field. -/
def ultra (L : Type) [NormedField L] [IsUltrametricDist L] (c : ℝ) (hc : 0 < c) : Tariff L :=
  .finite (NormedField.toAbsoluteValue L) IsUltrametricDist.norm_add_le_max c hc

section
variable {L : Type} [Field L] {v : Place K} {f : K →+* L} {τ : Tariff L}

theorem Realizes.compatible (h : τ.Realizes v f) :
    (v.tariffAt τ.scale τ.scale_pos).Compatible τ f :=
  v.tariffAt_compatible h.1

theorem Realizes.times (h : τ.Realizes v f) (r) (hr) :
    (τ.times r hr).Realizes v f := by
  simpa [Realizes,times_abs] using h

end

/-- Realizes at a finite place. -/
theorem realizes_finite {L : Type} [Field L] {v : FinPlace K}
    {f : K →+* L} {τ : Tariff L}
    (ha : ∀ x, τ.abs (f x) = v.toPlace.abv x)
    (he : ∃ σ : L →+* ℂ_[v.p.val], ∀ y, τ.abs y = ‖σ y‖) :
    τ.Realizes v.toPlace f := by
  refine ⟨ha, fun w e => ?_⟩
  obtain rfl := Place.finite_inj.mp e
  exact he

end Tensor.Tariff

namespace FinPlace

open Analysis.Langlands

variable (v : FinPlace K)

/-- Embed the completion into Mathlib's p-adic complex field. -/
theorem exists_cp_isometry :
    ∃ σ : v.Comp →+* ℂ_[v.p.val], Isometry σ := by
  let σ : v.Comp →ₐ[ℚ_[v.p.val]] ℂ_[v.p.val] := IsAlgClosed.lift
  exact ⟨σ.toRingHom,isometry_of_isAlgebraic σ⟩

theorem cp_realizes (f : K →+* ℂ_[v.p.val])
    (hf : ∀ x, ‖f x‖ = v.toPlace.abv x) (c) (hc) :
    (Tariff.ultra _ c hc).Realizes v.toPlace f :=
  Tariff.realizes_finite hf ⟨RingHom.id _,fun _ => rfl⟩

/-- Use the algebraic closure of the completion, with its norm. -/
theorem algClosure_realizes (c) (hc) :
    (Tariff.ultra (AlgClosure v.Comp) c hc).Realizes v.toPlace
      ((algebraMap v.Comp _).comp (algebraMap K _)) := by
  apply Tariff.realizes_finite
  · intro x
    change ‖algebraMap _ (AlgClosure v.Comp) (algebraMap K v.Comp x)‖ = _
    rw [norm_algebraMap', Place.norm_algebraMap]
  obtain ⟨σ,hσ⟩ := v.exists_cp_isometry
  let := normedAlgebraOfIsometry _ hσ
  let f : AlgClosure v.Comp →ₐ[v.Comp] ℂ_[v.p.val] := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun y =>
    ((isometry_of_isAlgebraic f).norm_map_of_map_zero (map_zero _) y).symm⟩

end FinPlace

namespace Place

open Langlands

/-- Tariff on the completion. -/
def compTariff (v : Place K) (c : ℝ) (hc : 0 < c) : Tariff v.Comp :=
  match v with
  | .finite _ => Tariff.ultra _ c hc
  | .infinite w => .infinite w.compEmbedding c hc

variable (v : Place K)

@[simp] theorem compTariff_abs (c) (hc) (x) : (v.compTariff c hc).abs x = ‖x‖ := by
  cases v with
  | finite => rfl
  | infinite w => exact w.isometry_compEmbedding.norm_map_of_map_zero (map_zero _) x

@[simp] theorem compTariff_scale (c) (hc) : (v.compTariff c hc).scale = c := by
  cases v <;> rfl

theorem compTariff_realizes (c) (hc) :
    (v.compTariff c hc).Realizes v (algebraMap K _) := by
  refine ⟨by simp [norm_algebraMap], fun w e => ?_⟩
  subst v
  obtain ⟨σ,hσ⟩ := w.exists_cp_isometry
  exact ⟨σ,fun y => (hσ.norm_map_of_map_zero (map_zero _) y).symm⟩

theorem tariffAt_realizes (c) (hc) :
    (v.tariffAt c hc).Realizes v (RingHom.id K) := by
  refine ⟨by simp, fun w e => ?_⟩
  subst v
  obtain ⟨σ,hσ⟩ := w.exists_cp_isometry
  refine ⟨σ.comp (algebraMap K _), fun x => ?_⟩
  rw [tariffAt_abs,RingHom.comp_apply,hσ.norm_map_of_map_zero (map_zero _), norm_algebraMap]

end Place
end OAI.NumberTheory.Langlands

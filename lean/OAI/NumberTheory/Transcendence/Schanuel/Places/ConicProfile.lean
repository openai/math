module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.JointMean
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Basic

/-!
# Product-formula means for conic profiles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

open Tensor Tensor.Flat ThermalPrice

/-- The thermal law within reach, after adjusting any given
product-formula mean. The exact profile is global. -/
def HasConicProfile : Prop :=
  ∃ v : Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧ Adjustable (Source v)

/-! ## Integrability helps -/

variable {X : Type} {v : Profile} {t : ℝ}

lemma conjugated_ne (σ : Arch) {x : X → ℂ} (hx : x ≠ 0) : σ ∘ x ≠ 0 :=
  fun h => hx (funext fun i => σ.injective ((congrFun h i).trans (map_zero σ).symm))

variable [Nonempty X]

lemma Sample.upper [Fintype X] (s : Sample v t) (L : Layout Plane X) (x : X → ℂ) :
    s.P.log L (s.σ ∘ x) ≤ ice v L x + t * Real.log (eu (s.σ ∘ x)) := by
  by_cases hx : x = 0
  · simp [hx, show s.σ ∘ 0 = (0 : X → ℂ) from funext fun _ => map_zero _,
      Thermal.log, s.P.zero, ice, v.zero]
  have hp := zero_lt_one.trans_le (v.one_le L hx)
  have hx' := conjugated_ne s.σ hx
  have he := eu_pos hx'
  rw [ice, ← Real.log_rpow he, ← Real.log_mul hp.ne' (Real.rpow_pos_of_pos he _).ne']
  exact Real.log_le_log (s.P.pos L hx') (s.friendly.upper L (by simp))

lemma ArchLogBounded.eu [Fintype X] (x : X → ℂ) :
    ArchLogBounded (fun σ => Real.log (eu (σ ∘ x))) := by
  classical
  by_cases hx : x = 0
  · subst x
    have e (σ : Arch) : σ ∘ (0 : X → ℂ) = 0 := funext fun _ => map_zero _
    simp_rw [e]
    exact ArchLogBounded.const _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  refine (LogBoundedOn.log (x i)).sandwich
    ((ArchLogBounded.const (Real.log (Fintype.card X))).add (.lmax x))
    (fun σ => Real.log_le_log ((Place.arch σ).abv.pos hi) (norm_le_eu (σ ∘ x) i)) ?_
  intro σ
  apply (Real.log_le_iff_le_exp (eu_pos (conjugated_ne σ hx))).mpr
  rw [Real.exp_add, Real.exp_log (by positivity)]
  calc
    _ = ThermalPrice.eu (∑ j, Pi.single j (σ (x j))) := by congr 1; funext j; simp [Pi.single_apply]
    _ ≤ _ := by
      refine (eu_sum ..).trans ?_
      simp only [eu_single]
      rw [← nsmul_eq_mul, ← Finset.card_univ]
      exact Finset.sum_le_card_nsmul _ _ _ (fun j _ => (Place.arch σ).le_exp_lmax x j)

lemma SampleLogBounded.eu [Fintype X] (x : X → ℂ) :
    SampleLogBounded (v := v) (t := t) (fun s => Real.log (eu (s.σ ∘ x))) :=
  (ArchLogBounded.eu x).comp _

lemma Sample.lower [Finite X] (s : Sample v t) (L : Layout Plane X) (x : X → ℂ) :
    t * (Place.arch s.σ).lmax x ≤ s.P.log L (s.σ ∘ x) := by
  by_cases hx : x = 0
  · simp [hx, show s.σ ∘ 0 = (0 : X → ℂ) from funext fun _ => map_zero _,
      Thermal.log, s.P.zero]
  rw [← le_div_iff₀' s.P.tpos]
  refine Place.lmax_le _ hx (fun i => ?_)
  rw [div_eq_mul_inv, Real.exp_mul, Thermal.exp_log _ _ (conjugated_ne _ hx)]
  exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (s.P.nonneg ..)
    s.P.tpos).mpr (s.P.lower L (s.σ ∘ x) i)

lemma SampleLogBounded.price [Finite X] (L : Layout Plane X) (x : X → ℂ) :
    SampleLogBounded (v := v) (t := t) (fun s => s.P.log L (s.σ ∘ x)) := by
  let := Fintype.ofFinite X
  exact ((LogBoundedOn.lmax x).const_mul t).sandwich
    ((SampleLogBounded.const (ice v L x)).add ((SampleLogBounded.eu x).const_mul t))
    (fun s => s.lower L x) (fun s => s.upper L x)

end OAI.NumberTheory.Transcendence.Schanuel.Places

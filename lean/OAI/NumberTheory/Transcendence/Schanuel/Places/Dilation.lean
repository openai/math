module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.AlgebraicClosure
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Scale

/-! # Translation and dilation -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}
variable {v : Profile} {g t u r : ℝ} {L L' : Layout Plane X}

lemma move_map (h : Move t L L' r) (hg : 0 < g) (hu : u = g*t) (z : Plane) :
    Move u (L.map (z + g • ·)) (L'.map (z + g • ·)) (g*r) := by
  obtain ⟨I,_,d,a,b,A,B,ok,trace,pay⟩ := h
  refine ⟨I, inferInstance, fun i => g • d i,
    fun i => z + g • a i, fun i => z + g • b i, A, B, ?_, ?_, ?_⟩
  · intro i
    exact ⟨smul_ne_zero hg.ne' (ok i).1,
      fun x y h => (ok i).2.1 x y (h _ rfl), fun x y h => (ok i).2.2 x y (h _ rfl)⟩
  · intro s x y he ha hb t ht
    apply trace t x y (he t ht)
    · rintro i rfl
      exact ha i (by simpa [smul_add, add_assoc] using ht)
    · rintro i rfl
      exact hb i (by simpa [smul_sub, add_sub_assoc] using ht)
  · refine (mul_le_mul_of_nonneg_left pay hg.le).trans_eq ?_
    rw [Finset.mul_sum, hu]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg hg.le]
    unfold reward
    have hn := norm_pos_iff.mpr (ok i).1
    field_simp

public lemma move_shift (h : Move t L L' r) (z : Plane) :
    Move t (L.map (z + ·)) (L'.map (z + ·)) r := by
  simpa using move_map h zero_lt_one (one_mul _).symm z

variable (hv : TightConic v)

@[expose] public def shift (hv : TightConic v) (z : Plane) (s : Sample v t) : Sample v t :=
  ⟨s.σ, _, s.friendly.translate hv.stable z⟩

public lemma shift_shift (a b : Plane) (s : Sample v t) :
    shift hv a (shift hv b s) = shift hv (a+b) s := by
  refine Sample.ext rfl (Thermal.ext fun L x => ?_)
  simp only [shift, Thermal.translate_ρ, ← Layout.map_comp, Function.comp_def, ← add_assoc]
  rw [add_comm b a]

variable [Finite X] [Nonempty X]

include hv in
public lemma due_shift (z : Plane) (x : X → ℂ) :
    due v (L.map (z + ·)) (L'.map (z + ·)) x r = due v L L' x r := by
  unfold due ice
  rw [hv.stable, hv.stable]

include hv in
lemma cold_resize (hg : 0 < g) (L : Layout Plane X) (x : X → ℂ) :
    v.ρ (L.map (g⁻¹ • ·)) x ^ g = v.ρ L x := by
  by_cases hx : x = 0
  · simp [hx, v.zero, Real.zero_rpow hg.ne']
  have e := PeriodRelations.Score.Conic.log_smul hv.conic L x id (inv_pos.mpr hg).le
  simp only [Layout.map_id, id_eq] at e
  rw [← v.rpow_log _ hx, ← Real.rpow_mul (by positivity), e,
    mul_comm _ g, mul_inv_cancel_left₀ hg.ne', v.rpow_log _ hx]

include hv in
lemma due_resize (hg : 0 < g) {x : X → ℂ} (hx : x ≠ 0) :
    g * due v (L.map (g⁻¹ • ·)) (L'.map (g⁻¹ • ·)) x (g⁻¹*r) =
      due v L L' x r := by
  unfold due ice
  rw [mul_add, mul_inv_cancel_left₀ hg.ne', mul_sub, mul_left_comm g,
    ← Real.log_rpow (ice_pos_exp _ _ hx), ← Real.log_rpow (ice_pos_exp _ _ hx),
    cold_resize hv hg, cold_resize hv hg]

def resize (hv : TightConic v) (hg : 0 < g) (s : Sample v 1) : Sample v g :=
  ⟨s.σ, _, s.friendly.dilate hg (mul_one _).symm (cold_resize hv hg)⟩

variable {μ : Law} (ℬ : JointMean μ v 1)

lemma ride (hg : 0 < g) (z : Plane) (s : Sample v 1) :
    shift hv z (resize hv hg s) = resize hv hg (ℬ.slide (g⁻¹ • z) s) := by
  refine Sample.ext (ℬ.slide_σ ..).symm (Thermal.ext fun L x => ?_)
  simp only [shift, resize, Thermal.translate_ρ, Thermal.dilate_ρ, ℬ.slide_ρ,
    ← Layout.map_comp, Function.comp_def, smul_add]

include hv ℬ in
public theorem source : Source v μ := by
  intro g hg
  refine ⟨{
    arch := ℬ.arch.comp (LinearMap.funLeft ℝ ℝ (resize hv hg))
    nonneg := fun {f} hf h => ℬ.nonneg (hf.comp (resize hv hg)) (fun _ => h _)
    project := ℬ.project
    bridge := ?_
    slide := shift hv
    slide_σ := fun _ _ => rfl
    slide_ρ := fun z s _ _ _ L x => s.P.translate_ρ z L x
    stationary := ?_ }⟩
  · intro X _ _ L L' r h x hx
    have h' : Move 1 (L.map (g⁻¹ • ·)) (L'.map (g⁻¹ • ·)) (g⁻¹*r) := by
      simpa using move_map h (inv_pos.mpr hg) (inv_mul_cancel₀ hg.ne').symm 0
    change due v L L' x r ≤ ℬ.arch (fun s => (resize hv hg s).P.log L (s.σ ∘ x)) + _
    rw [← due_resize hv hg hx]
    refine (mul_le_mul_of_nonneg_left (ℬ.bridge h' x hx) hg.le).trans_eq ?_
    simp only [one_mul, mul_add, resize, Thermal.dilate_log, mean_const_mul]
  · intro z f hf
    change ℬ.arch (fun s => f (shift hv z (resize hv hg s))) = _
    simp_rw [ride hv ℬ]
    exact ℬ.stationary _ (hf.comp (resize hv hg))

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places

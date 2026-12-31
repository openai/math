module

public import OAI.NumberTheory.Langlands.Profile.Mean
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-! # The nonunitary right action under profile means -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open TimeGroup Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] (V : HilbRep (TimeGroup G))

namespace HilbRep

/-- Act on the right with squared length factor `scale`. -/
def ride (z : TimeGroup G) : V →L[ℂ] V :=
  (Real.sqrt z.scale : ℂ) • V.ρ z⁻¹

theorem ride_one (x : V) : V.ride 1 x = x := by
  simp [ride]

theorem ride_mul (z w : TimeGroup G) (x : V) :
    V.ride (z*w) x = V.ride w (V.ride z x) := by
  simp only [ride, mul_inv_rev, scale_mul, Real.sqrt_mul (scale_pos z).le,
    Complex.ofReal_mul, _root_.smul_apply, V.ρ_mul, map_smul, smul_smul]

theorem ride_ρ {w z : TimeGroup G} (h : Commute z w) (x : V) :
    V.ride z (V.ρ w x) = V.ρ w (V.ride z x) := by
  simp only [ride, _root_.smul_apply, map_smul, ← V.ρ_mul, h.inv_left.eq]

theorem continuous_ride [IsTopologicalGroup G] (x : V) :
    Continuous (fun z => V.ride z x) :=
  (Complex.continuous_ofReal.comp continuous_scale.sqrt).smul
    ((V.continuous_ρ x).comp continuous_inv)

variable {V}

theorem Unitary.norm_ride (h : V.Unitary) (z) (x : V) :
    ‖V.ride z x‖ = Real.sqrt z.scale * ‖x‖ := by
  rw [ride, _root_.smul_apply, norm_smul, h,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem Unitary.tendsto_ride [IsTopologicalGroup G] (h : V.Unitary)
    {I : Type*} {l : Filter I}
    {z : I → TimeGroup G} {w} (hz : Tendsto z l (𝓝 w))
    {x : I → V} {y} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => V.ride (z i) (x i)) l (𝓝 (V.ride w y)) := by
  refine ((V.continuous_ride y).continuousAt.tendsto.comp hz).congr_dist ?_
  simpa only [Function.comp_apply, dist_eq_norm, ← map_sub, h.norm_ride, sub_self,
    norm_zero, mul_zero] using
    ((continuous_scale.continuousAt.tendsto.comp hz).sqrt.mul
      (tendsto_const_nhds.sub hx).norm (a := Real.sqrt (scale w)) (b := ‖y-y‖))

end HilbRep

namespace Profile

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem mean_eq_integral (p : Profile G) (x : V) :
    p.mean V x = ∫ z, p z • V.ride z x ∂kappa G := by
  simpa only [HilbRep.ride, _root_.smul_apply, Complex.coe_smul,
    scale, Real.exp_half] using p.mean_apply' V x

theorem mean_test (p : Profile G) (x : V) (L : V →L[ℝ] ℝ) :
    L (p.mean V x) = ∫ z, p z * L (V.ride z x) ∂kappa G := by
  simpa only [mean_eq_integral, map_smul, smul_eq_mul] using
    (L.integral_comp_comm (p.integrable_smul_continuous (V.continuous_ride x))).symm

open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

theorem mean_pair (p : Profile G) (x : V)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (j : V →L[ℂ] E) (y : E) :
    ⟪j (p.mean V x), y⟫_ℝ = ∫ z, p z * ⟪j (V.ride z x), y⟫_ℝ ∂kappa G := by
  simp_rw [real_inner_comm y _]
  exact p.mean_test V x ((innerSL ℝ y).comp (j.restrictScalars ℝ))

end Profile
end OAI.NumberTheory.Langlands

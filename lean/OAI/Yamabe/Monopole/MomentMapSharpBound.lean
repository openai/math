module
public import OAI.Yamabe.Monopole.OrbitPhases
public import OAI.Yamabe.Monopole.MomentMapCoordinates

namespace OAI

/-!
Transfer of the sharp moment inequality to spinor coordinates.
-/

public noncomputable section
namespace Yamabe.Monopole.Orbit

open Yamabe.MomentMap hiding Axis Weight
open Yamabe.MomentMap.Calibration

theorem constrained_toMomentCoordinates (x : Spinor)
    (hm : GaugeAlgebra.node (some 1) (Spinor.moment x 0) = Spinor.moment x 0)
    (hr : Spinor.moment x 1 = 0)
    (hi : Spinor.moment x 2 = 0) :
    constrained (Spinor.toMomentCoordinates x) := by
  constructor
  · intro i h
    have h' : Axis.node i ≠ some 1 := by
      rcases i with ⟨k,h⟩|_
      · simp_all [isB]
      · simp
    rw [← Spinor.moment_zero_toMomentCoordinates, ← hm, GaugeAlgebra.node_apply, ite_eq_right h']
  · intro i
    rw [← Spinor.moment_cross_toMomentCoordinates, hr, hi]
    rfl

theorem bNorm_toMomentCoordinates (x : Spinor) :
    bNormSq (Spinor.toMomentCoordinates x) = ‖GaugeAlgebra.node (some 1) (Spinor.moment x 0)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, GaugeAlgebra.inner_eq]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
    Spinor.moment_zero_toMomentCoordinates, bNormSq, pow_two]

theorem sharp_intrinsic (x : Spinor)
    (hm : GaugeAlgebra.node (some 1) (Spinor.moment x 0) = Spinor.moment x 0)
    (hr : Spinor.moment x 1 = 0)
    (hi : Spinor.moment x 2 = 0) :
    ‖x‖ ^ 2 ≤ ‖Spinor.moment x 0‖ := by
  have h := sharp (constrained_toMomentCoordinates x hm hr hi)
  rw [Spinor.normSq_toMomentCoordinates, bNorm_toMomentCoordinates, hm] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

theorem toMomentCoordinates_v (i : CalibratedOrbit) : Spinor.toMomentCoordinates i.v = i.coord := by
  funext w; simp

theorem norm_v (i : CalibratedOrbit) : ‖i.v‖ = 1 := by
  have h := (calibrated_coord i).1
  rw [← toMomentCoordinates_v, Spinor.normSq_toMomentCoordinates] at h
  nlinarith [norm_nonneg i.v]

theorem moment_v (i : CalibratedOrbit) :
    Spinor.moment i.v = DualityComponents.mk (GaugeAlgebra.basis (.inl (1,0))) 0 0 := by
  obtain ⟨hm, hn⟩ := (calibrated_coord i).2
  ext a j
  fin_cases a <;> simp [Spinor.moment_zero_toMomentCoordinates, Spinor.moment_one_toMomentCoordinates, Spinor.moment_two_toMomentCoordinates,
    toMomentCoordinates_v, hm, hn]

private def extract (i : Axis) : LieCoordinates →ₗ[ℝ] ℝ :=
  let re (j : Axis) : LieCoordinates →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.proj j)
  let im (j : Axis) : LieCoordinates →ₗ[ℝ] ℝ := Complex.imLm.comp (LinearMap.proj j)
  match i with
  | .inr _ => re i
  | .inl (k,h) => if h = 2 then im (.inl (k,2)) else re i

private theorem extract_generator (i j : Axis) :
    extract i (generator j) = if i = j then 1 else 0 := by
  rcases i with ⟨k,h⟩|⟨⟩ <;> rcases j with ⟨m,l⟩|⟨⟩
  · fin_cases h <;> fin_cases l <;> by_cases e : k = m <;>
      simp [extract, generator, direction, e, eq_comm (a := m) (b := k)]
  · fin_cases h <;> simp [extract, generator, direction]
  · fin_cases l <;> simp [extract, generator, direction]
  · simp [extract, generator, direction]

private def lift (T : GaugeAlgebra) : LieCoordinates := ∑ i, (T i) • generator i

private theorem extract_lift (T : GaugeAlgebra) (i : Axis) : extract i (lift T) = T i := by
  simp [lift, extract_generator, -Fintype.sum_sum_type]

private theorem toMomentCoordinates_herm (T : GaugeAlgebra) (x : Spinor) :
    Spinor.toMomentCoordinates (Spinor.herm T x) =
      infinitesimal (Spinor.toMomentCoordinates x) (lift T) := by
  have e : T = ∑ i, (T i) • GaugeAlgebra.basis i := by ext; simp [-Fintype.sum_sum_type]
  conv_lhs => rw [e, map_sum, sum_apply, map_sum]
  rw [lift, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_apply,
    ← Complex.coe_smul, map_smul, Spinor.toMomentCoordinates_herm_basis, ← Complex.coe_smul, map_smul]
  rfl

theorem reg_act_zero (T : GaugeAlgebra) (h : Spinor.act T CalibratedOrbit.regularOrbit.v = 0) :
    T = 0 := by
  have e := toMomentCoordinates_herm T CalibratedOrbit.regularOrbit.v
  rw [Spinor.herm_def, h, smul_zero, map_zero, toMomentCoordinates_v, CalibratedOrbit.coord, regular_momentCoordinates] at e
  have hl : lift T = 0 := star_injective (e.symm.trans (map_zero _).symm)
  ext i
  rw [← extract_lift, hl, map_zero, GaugeAlgebra.zero_apply]

end Yamabe.Monopole.Orbit

end

end OAI

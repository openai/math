module

public import OAI.Yamabe.Monopole.AlmostKahlerKernel
public import OAI.Yamabe.Monopole.AlmostKahlerNatural
public import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Monopole.AlmostKahlerAdapted
import OAI.Yamabe.Manifolds.Alternating.LowDegree
import OAI.Yamabe.Monopole.SpinInfinitesimal
public import OAI.Yamabe.Monopole.AlmostKahlerValidMetric
import OAI.Yamabe.Monopole.SpinFull
import OAI.Yamabe.Manifolds.Solder.SolderConnection
import OAI.Yamabe.Manifolds.Bundle.CovariantExterior
import OAI.Yamabe.Manifolds.FormWedge
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle

namespace OAI

/-!
# Solving the alternation system

In an adapted coframe, show uniqueness and a universal bound for any
positive-spin correction satisfying the constraints. Show also that we
can test the constraints just on a single representative. Finally solve
for the correction given the alternations of Levi-Civita.
-/

set_option autoImplicit false

public noncomputable section

namespace Yamabe.Monopole.TwistedAlmostKahler.Correction
open Manifolds
open scoped Yamabe.NormedInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Complex (I)
open SO4 (posProj)

local notation "HolonomyTransfer" => E →L[ℝ] Lie SO4

section Action

open scoped Quaternion
open E4 (quat)

private theorem axes_quat (t : Lie SO4) (x : E4) :
    quat (OrthogonalAction.actionDerivative SO4 E4 t x) =
      ImaginaryQuaternion.quat t.2 * quat x - quat x * ImaginaryQuaternion.quat t.1 :=
  SO4.quat_gl_dLie t x

private theorem pair_quat (θ : E →L[ℝ] E4) (x y : E) :
    (omega θ ![x,y], beta θ ![x,y]) = proj (star (quat (θ x)) * quat (θ y)) := by
  rw [omega_quat, beta_quat]
  rfl

private theorem action {θ : E →L[ℝ] E4} (hθ : θ.IsInvertible)
    (t : Lie SO4) (x y : E) :
    (act θ t (omega θ) x y, act θ t (beta θ) x y) =
      response (θ x) (θ y) (posProj t) := by
  let A := θ.inverse ∘L (OrthogonalAction.actionDerivative SO4 E4 t) ∘L θ
  change -(omega θ ![A x,y], beta θ ![A x,y]) -
    (omega θ ![x,A y], beta θ ![x,A y]) = _
  have ha (u : E) :
      quat (θ (A u)) = ImaginaryQuaternion.quat t.2 * quat (θ u) - quat (θ u) * ImaginaryQuaternion.quat t.1 := by
    simp only [A, ContinuousLinearMap.comp_apply, hθ.self_apply_inverse, axes_quat]
  rw [pair_quat, pair_quat, ← map_neg, ← map_sub, ha, ha, response_def]
  apply congrArg proj
  simp [mul_sub, add_mul, mul_assoc]
  abel

private theorem cycle_response {θ : E →L[ℝ] E4} (hθ : θ.IsInvertible)
    (T : HolonomyTransfer) (x y z : E) :
    (cycle θ T (omega θ) x y z, cycle θ T (beta θ) x y z) =
      triangle (θ x) (θ y) (θ z) (posProj ∘L T ∘L θ.inverse) := by
  simp only [triangle_def, ContinuousLinearMap.comp_apply, hθ.inverse_apply_self,
    ← action hθ]
  rfl

end Action

section Measurement

variable {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4} {g : Gram E} {N₀ N : Alternating E ℂ 3}

private theorem measure_fit (h : Represents g a θ N₀ N) (T : HolonomyTransfer) (hT : Fits a θ T) :
    measurement (posProj ∘L T ∘L θ.inverse) = fun i => (0, wedgeCoefficients θ N₀ i) := by
  have htri (i j k : Fin 4) :
      triangle (E4.basis i) (E4.basis j) (E4.basis k) (posProj ∘L T ∘L θ.inverse) =
        (0, -N₀ ![frame θ i, frame θ j, frame θ k]) := by
    have hf := hT.2 _ _ _ _ h.mem (frame θ i) (frame θ j) (frame θ k)
    rw [← apply_frame _ h.inv i, ← apply_frame _ h.inv j, ← apply_frame _ h.inv k,
      ← cycle_response h.inv, hf.1, hf.2]
  rw [measurement_def]
  unfold E4.e0 E4.e1 E4.e2 E4.e3
  rw [htri, htri, htri, htri]
  funext i
  rw [wedgeCoefficients_entries θ N₀ h.inv i]
  fin_cases i <;> simp

private theorem unique (h : Represents g a θ N₀ N) (T U : HolonomyTransfer)
    (ht : Fits a θ T) (hu : Fits a θ U) : T = U := by
  have hm := measurement_injective ((measure_fit h T ht).trans (measure_fit h U hu).symm)
  apply ContinuousLinearMap.ext
  intro x
  have he := DFunLike.congr_fun hm (θ x)
  simp only [ContinuousLinearMap.comp_apply, h.inv.inverse_apply_self] at he
  exact Prod.ext he ((ht.1 x).trans (hu.1 x).symm)

end Measurement

/-- Universal estimate in a representative coframe. -/
theorem bound_base :
    ∃ K : ℝ, 0 < K ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4} {g : Gram E} {N₀ N : Alternating E ℂ 3},
        Represents g a θ N₀ N →
        ‖adjust a θ ∘L θ.inverse‖ ≤ K * (torsion g a).bare := by
  obtain ⟨K,hK,hmeasure⟩ := measurement_bound
  refine ⟨K,hK,?_⟩
  intro E _ _ a θ g N₀ N h
  rw [h.torsion_eq]
  change _ ≤ K * ‖wedgeCoefficients θ N₀‖
  rcases adjust_or a θ with ht|hz
  · let T := adjust a θ
    let B := posProj ∘L T ∘L θ.inverse
    have hle : ‖T ∘L θ.inverse‖ ≤ ‖B‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
      have he : ‖T (θ.inverse x)‖ = ‖B x‖ := by
        change max ‖B x‖ ‖(T (θ.inverse x)).2‖ = ‖B x‖
        rw [ht.1, norm_zero, max_eq_left (norm_nonneg _)]
      rw [ContinuousLinearMap.comp_apply, he]
      exact B.le_opNorm x
    refine (hle.trans (hmeasure B)).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    rw [measure_fit h T ht]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    change max ‖(0:ℝ)‖ ‖wedgeCoefficients θ N₀ i‖ ≤ _
    rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact PiLp.norm_apply_le _ _
  · rw [hz]
    simp only [ContinuousLinearMap.zero_comp, norm_zero]
    positivity

section Solving

open scoped ComplexConjugate

private theorem cycle_neg (θ : E →L[ℝ] E4) (T : HolonomyTransfer) (ω : Alternating E ℝ 2)
    (x y z : E) :
    cycle θ T (-ω) x y z = -cycle θ T ω x y z := by
  simp only [cycle, act, ContinuousAlternatingMap.neg_apply]
  abel

private theorem cycle_phase (θ : E →L[ℝ] E4) (T : HolonomyTransfer) (w : ℂ)
    (β : Alternating E ℂ 2) (x y z : E) :
    cycle θ T (w • β) x y z = w • cycle θ T β x y z := by
  simp only [cycle, act, ContinuousAlternatingMap.smul_apply, smul_add, smul_sub, smul_neg]

private theorem cycle_bar (θ : E →L[ℝ] E4) (T : HolonomyTransfer) (β : Alternating E ℂ 2)
    (x y z : E) :
    cycle θ T (bar β) x y z = conj (cycle θ T β x y z) := by
  simp only [cycle, act, bar_apply, map_add, map_sub, map_neg]

private theorem adjust_eq_of_center {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4}
    {g : Gram E} {N₀ N : Alternating E ℂ 3}
    (h : Represents g a θ N₀ N) (T : HolonomyTransfer) (hneg : ∀ x, (T x).2 = 0)
    (ho : ∀ x y z, cycle θ T (omega θ) x y z = 0)
    (hb : ∀ x y z, cycle θ T (beta θ) x y z = -N₀ ![x,y,z]) :
    adjust a θ = T := by
  suffices hf : Fits a θ T from adjust_eq hf (fun _ ht => unique h _ _ ht hf)
  refine ⟨hneg, ?_⟩
  intro ω β N₀' N' hm x y z
  rw [h.formOrbit] at hm
  obtain ⟨w,_,hm⟩ := hm
  simp only [Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · rw [ho, cycle_phase, hb, smul_neg, ContinuousAlternatingMap.smul_apply]
    exact ⟨rfl,rfl⟩
  · rw [cycle_neg, ho, neg_zero, cycle_phase, cycle_bar, hb, map_neg, smul_neg,
      ContinuousAlternatingMap.smul_apply, bar_apply]
    exact ⟨rfl,rfl⟩

/-- Positive-spin inclusion. -/
@[expose] def up : ImaginaryQuaternion →L[ℝ] Lie SO4 := .inl ℝ _ _

theorem posProj_up (t : ImaginaryQuaternion) : posProj (up t) = t := rfl

/-- Action generator per unit of α. -/
@[expose] def gen : ℝ →L[ℝ] ImaginaryQuaternion :=
  (- (2:ℝ)⁻¹) • ContinuousLinearMap.toSpanSingleton ℝ ImaginaryQuaternion.Z

theorem gen_apply (r : ℝ) : gen r = (-r / 2) • ImaginaryQuaternion.Z := by
  simp [gen, smul_smul, div_eq_mul_inv, mul_comm]

private theorem response_gen (θ : E →L[ℝ] E4) (x y : E) (r : ℝ) :
    response (θ x) (θ y) (gen r) = (0, -I * (r • beta θ ![x,y])) := by
  rw [response_def, gen_apply, beta_quat]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize star _ * E4.quat _ = q
  simp [proj_def, ImaginaryQuaternion.Z, Complex.ext_iff]
  constructor <;> ring

private theorem beta_swap (θ : E →L[ℝ] E4) (x y : E) :
    beta θ ![x,y] = -beta θ ![y,x] := by
  simp only [beta_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sub]

private theorem cycle_diagonal {θ : E →L[ℝ] E4} (hθ : θ.IsInvertible)
    (A : HolonomyTransfer) (α : Alternating E ℝ 1) (ha : ∀ x, posProj (A x) = gen (Alternating.to1 α x))
    (x y z : E) :
    (cycle θ A (omega θ) x y z, cycle θ A (beta θ) x y z) =
      (0, -I * Alternating.scalarWedge α (beta θ) ![x,y,z]) := by
  rw [cycle_response hθ, triangle_def, Alternating.scalarWedge_one_two]
  simp only [ContinuousLinearMap.comp_apply, hθ.inverse_apply_self, ha, response_gen,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [beta_swap θ z x]
  simp [mul_add, sub_eq_add_neg]

theorem solve_center {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4}
    {g : Gram E} {N₀ N : Alternating E ℂ 3}
    (h : Represents g a θ N₀ N) (A : HolonomyTransfer) (α : Alternating E ℝ 1)
    (ho : ∀ x y z, cycle θ A (omega θ) x y z = 0)
    (hb : ∀ x y z, N₀ ![x,y,z] =
      cycle θ A (beta θ) x y z + I * Alternating.scalarWedge α (beta θ) ![x,y,z]) :
    adjust a θ = up ∘L ((gen ∘L Alternating.to1 α) - (posProj ∘L A)) := by
  let T := up ∘L ((gen ∘L Alternating.to1 α) - (posProj ∘L A))
  have ha (x : E) : posProj ((T + A) x) = gen (Alternating.to1 α x) := by
    simp only [T, add_apply, map_add, ContinuousLinearMap.comp_apply,
      posProj_up, sub_apply, sub_add_cancel]
  have hc (x y z : E) :
      (cycle θ T (omega θ) x y z, cycle θ T (beta θ) x y z) =
        (0, -N₀ ![x,y,z]) := by
    have hadd : posProj ∘L (T + A) ∘L θ.inverse =
        (posProj ∘L T ∘L θ.inverse) + (posProj ∘L A ∘L θ.inverse) :=
      ContinuousLinearMap.ext fun x => map_add posProj (T (θ.inverse x)) (A (θ.inverse x))
    have hm := cycle_diagonal h.inv (T + A) α ha x y z
    rw [cycle_response h.inv, hadd, map_add, ← cycle_response h.inv, ← cycle_response h.inv,
      ho, neg_mul] at hm
    rw [hb, eq_sub_iff_add_eq.mpr hm]
    simp [sub_eq_add_neg]
  exact adjust_eq_of_center h T (fun _ => rfl)
    (fun x y z => congrArg Prod.fst (hc x y z))
    (fun x y z => congrArg Prod.snd (hc x y z))

end Solving

end Yamabe.Monopole.TwistedAlmostKahler.Correction

end
end OAI

namespace OAI

/-!
# Alternating the Levi-Civita action

For two-forms with constant components in a coframe, the alternated
LC action is their exterior differential. This follows from Cartan's
first structure equation and Leibniz. Specialized to an twisted almost-Kähler presentation
this lets us solve the alternation constraints.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds Correction
open SO4 (posProj)
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
    {x : X} {e : Solder X E4}

local notation "𝟙" => (1 : Bundle X SO4)

private theorem first (he : 𝟙.SmoothSolderAt 1 e x) (u v : E) :
    exteriorDerivative (fun y => Alternating.of1 (e y)) x ![u,v] =
      OrthogonalAction.actionDerivative SO4 E4 (e.leviCivita 𝟙 x v) (e x u) - OrthogonalAction.actionDerivative SO4 E4 (e.leviCivita 𝟙 x u) (e x v) := by
  have hp := he.leviCivita_parallel SO4.full Bundle.regularAt_one
  rw [Bundle.push_one] at hp
  let A := Connection.push (OrthogonalAction.rot SO4 E4) (e.leviCivita 𝟙)
  have hz : Bundle.covariantExterior 1 A (fun y => Alternating.of1 (e y)) x ![u,v] = 0 := by
    rw [Bundle.covariantExterior_of1_apply _ _ _ e.metric.leviCivita, hp, Bundle.SmoothFiberMetricAt.leviCivita_symm he.metric u v]
    simp
  rw [Bundle.covariantExterior, Bundle.covariantExteriorWithin_trivial, Alternating.castDegree_rfl, ContinuousAlternatingMap.add_apply,
    Alternating.wedge_one_one, Alternating.to1_of1, Alternating.to1_of1] at hz
  have hz' := eq_neg_of_add_eq_zero_left hz
  rw [neg_sub] at hz'
  exact hz'

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem cycle_wedge (he : 𝟙.SmoothSolderAt 1 e x)
    (B : E4 →L[ℝ] E4 →L[ℝ] V) (u v w : E) :
    cycle (e x) (e.leviCivita 𝟙 x) (Alternating.wedge B (Alternating.of1 (e x)) (Alternating.of1 (e x))) u v w =
      exteriorDerivative (fun y => Alternating.wedge B (Alternating.of1 (e y)) (Alternating.of1 (e y))) x ![u,v,w] := by
  have hv : ((1 : VectorBundle X E4).forms 1).SmoothSectionAt 1 (fun y => Alternating.of1 (e y)) x := he.1.alternatingTensors_of1
  rw [exteriorDerivative_wedge hv hv, pow_one, neg_one_smul, Alternating.castDegree_rfl,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    Alternating.wedge_two_one, Alternating.wedge_one_two]
  simp only [cycle, act, Alternating.wedge_one_one, Alternating.to1_of1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, first he,
    ContinuousLinearMap.comp_apply, he.isInvertible.self_apply_inverse,
    map_sub, sub_apply]
  abel

private theorem cycle_constant (he : 𝟙.SmoothSolderAt 1 e x)
    (ρ : Alternating E4 V 2) (ω : Form X V 2) (hω : ∀ y, ω y = Alternating.pull (e y) ρ)
    (u v w : E) :
    cycle (e x) (e.leviCivita 𝟙 x) (ω x) u v w = exteriorDerivative ω x ![u,v,w] := by
  let B := ((2:ℝ)⁻¹) •
    (Alternating.equiv1.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L Alternating.contractL.flip ρ)
  have hb (x y : E4) : B x y = (2:ℝ)⁻¹ • ρ ![x,y] :=
    congrArg ((2:ℝ)⁻¹ • ·) (Alternating.to1_contract x ρ y)
  have hw : ω = fun y => Alternating.wedge B (Alternating.of1 (e y)) (Alternating.of1 (e y)) := by
    funext y
    rw [hω]
    apply ContinuousAlternatingMap.ext
    intro t
    have hs := ρ.map_swap (e y ∘ t) (show (0 : Fin 2) ≠ 1 by decide)
    rw [show (e y ∘ t) ∘ Equiv.swap 0 1 = ![e y (t 1), e y (t 0)] from
      funext fun i => by fin_cases i <;> rfl] at hs
    change ρ ![_,_] = -ρ (e y ∘ t) at hs
    change ρ (e y ∘ t) = _
    rw [Alternating.wedge_one_one, Alternating.to1_of1, hb, hb, hs,
      show e y ∘ t = ![e y (t 0), e y (t 1)] from funext fun i => by fin_cases i <;> rfl]
    module
  rw [hw]
  exact cycle_wedge he B u v w

theorem Presents.solve {o : Orientation X} {g : Riemannian X} {a : X → TwistedAlmostKahler E}
    {α : Form X ℝ 1}
    (h : Presents o g a e α x) :
    adjust (a x) (e x) =
      up ∘L ((gen ∘L Alternating.to1 (α x)) - (posProj ∘L e.leviCivita 𝟙 x)) := by
  have he : (𝟙).SmoothSolderAt 1 e x := h.goodA.of_le le_top
  apply solve_center h.represents
  · intro u v w
    rw [cycle_constant he (omega (.id ℝ E4)) (fun y => omega (e y))
      (fun y => omega_comp (.id ℝ E4) (e y)) u v w, h.dr_omega]
    rfl
  · intro u v w
    rw [cycle_constant he (beta (.id ℝ E4)) (fun y => beta (e y))
      (fun y => beta_comp (.id ℝ E4) (e y)) u v w]
    rfl

end Yamabe.Monopole.TwistedAlmostKahler

end

end OAI

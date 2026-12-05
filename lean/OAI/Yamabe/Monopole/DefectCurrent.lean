module

public import OAI.Yamabe.Monopole.DefectSymmetry
public import OAI.Yamabe.Manifolds.Alternating.Basic
public import OAI.Yamabe.NormedInstances.Basic
import OAI.Yamabe.Manifolds.Alternating.LowDegree

namespace OAI

/-!
Formulas for the two currents in a frame. Invariance under frame changes,
and uniform bounds in terms of the kinetic density.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Monopole.Defect.PointwiseIdentity
open Manifolds
open scoped NormedInstances ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rpiece (B : Spinor → Spinor →L[ℝ] ℝ)
    (W : Alternating E ℝ 2) (v : Spinor) (U : Alternating E Spinor 1) : Alternating E ℝ 3 :=
  Alternating.scalarWedge W (Alternating.map (B v) U)

def spinorWedgeTerm (B : Spinor → Spinor →L[ℝ] ℂ)
    (H : Alternating E ℂ 2) (v : Spinor) (U : Alternating E Spinor 1) : Alternating E ℂ 3 :=
  Alternating.wedge (ContinuousLinearMap.mul ℝ ℂ) H (Alternating.map (B v) U)

def curr₁ (φ : Spinor → ℂ)
    (W : Alternating E ℝ 2) (H : Alternating E ℂ 2)
    (v : Spinor) (U : Alternating E Spinor 1) : Alternating E ℝ 3 :=
  (2:ℝ) • (rpiece eta W v U + Alternating.map Complex.reCLM (spinorWedgeTerm (tau φ) H v U))

def curr₂ (θ : Spinor → Spinor →L[ℝ] ℝ)
    (W : Alternating E ℝ 2) (v : Spinor) (U : Alternating E Spinor 1) : Alternating E ℝ 3 :=
  (2:ℝ) • rpiece θ W v U

/-- Transition relation on two adapted frame presentations: pure phase
or phase with conjugation, and gauge action. -/
def Compatible (f : Spinor → Spinor) (W W' : Alternating E ℝ 2) (H H' : Alternating E ℂ 2) : Prop :=
  ∃ (z : Circle) (g : CoveringGaugeGroup),
    (W' = W ∧
      (∀ p, H' p = ((z : ℂ)^2)⁻¹ * H p) ∧
      ∀ v, f v = (z : ℂ) • Spinor.gaugeLift0 g v)
    ∨
    (W' = -W ∧
      (∀ p, H' p = ((z : ℂ)^2)⁻¹ * conj (H p)) ∧
      ∀ v, f v = (z : ℂ) • Spinor.gaugeLift0 g (Spinor.j v))

section

variable {W W' : Alternating E ℝ 2} {H H' : Alternating E ℂ 2} {U U' : Alternating E Spinor 1}
  {v v' : Spinor} {θ : Spinor → Spinor →L[ℝ] ℝ} {B : Spinor → Spinor →L[ℝ] ℂ}
  {φ : Spinor → ℂ} {f : Spinor → Spinor}

private lemma rpiece_congr
    (h : ∀ p q, W' p * θ v' (Alternating.to1 U' q) = W p * θ v (Alternating.to1 U q)) :
    rpiece θ W' v' U' = rpiece θ W v U := by
  ext p
  simp only [rpiece, Alternating.scalarWedge_two_one, Alternating.to1_map, ContinuousLinearMap.comp_apply,
    smul_eq_mul, h]

private lemma spinorWedgeTerm_congr
    (h : ∀ p q, (H' p * B v' (Alternating.to1 U' q)).re =
                 (H p * B v (Alternating.to1 U q)).re) :
    Alternating.map Complex.reCLM (spinorWedgeTerm B H' v' U') =
      Alternating.map Complex.reCLM (spinorWedgeTerm B H v U) := by
  ext p
  simp only [Alternating.map_apply, spinorWedgeTerm, Alternating.wedge_two_one, Alternating.to1_map,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    Complex.reCLM_apply, Complex.add_re, Complex.sub_re, h]

lemma Compatible.rpiece_eq (h : Compatible f W W' H H') (hθ : NaturalReal θ)
    (hv : v' = f v) (hU : ∀ q, Alternating.to1 U' q = f (Alternating.to1 U q)) :
    rpiece θ W' v' U' = rpiece θ W v U := by
  apply rpiece_congr
  intro p q
  rw [hv, hU]
  obtain ⟨z, g, ⟨hW, _, hf⟩ | ⟨hW, _, hf⟩⟩ := h
  · rw [hf, hf, hθ.phase, hθ.gauge, hW]
  · rw [hf, hf, hθ.phase, hθ.gauge, hθ.anti, hW]
    exact neg_mul_neg ..

lemma Compatible.real_spinorWedgeTerm_eq (h : Compatible f W W' H H') (hB : NaturalComplex B)
    (hv : v' = f v) (hU : ∀ q, Alternating.to1 U' q = f (Alternating.to1 U q)) :
    Alternating.map Complex.reCLM (spinorWedgeTerm B H' v' U') =
      Alternating.map Complex.reCLM (spinorWedgeTerm B H v U) := by
  apply spinorWedgeTerm_congr
  intro p q
  rw [hv, hU]
  obtain ⟨z, g, hh⟩ := h
  have hz : (z : ℂ)^2 ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero z)
  rcases hh with ⟨_, hH, hf⟩ | ⟨_, hH, hf⟩
  · rw [hf, hf, hB.phase, hB.gauge, hH, mul_mul_mul_comm, inv_mul_cancel₀ hz, one_mul]
  · rw [hf, hf, hB.phase, hB.gauge, hB.anti, hH, mul_mul_mul_comm,
      inv_mul_cancel₀ hz, one_mul, ← map_mul, Complex.conj_re]

lemma Compatible.curr₁_eq (h : Compatible f W W' H H') (hφ : NaturalPhi φ)
    (hv : v' = f v) (hU : ∀ q, Alternating.to1 U' q = f (Alternating.to1 U q)) :
    curr₁ φ W' H' v' U' = curr₁ φ W H v U := by
  rw [curr₁, curr₁, h.rpiece_eq eta_natural hv hU, h.real_spinorWedgeTerm_eq (tau_natural hφ) hv hU]

lemma Compatible.curr₂_eq (h : Compatible f W W' H H') (hθ : NaturalReal θ)
    (hv : v' = f v) (hU : ∀ q, Alternating.to1 U' q = f (Alternating.to1 U q)) :
    curr₂ θ W' v' U' = curr₂ θ W v U := by
  rw [curr₂, curr₂, h.rpiece_eq hθ hv hU]

end

open scoped RealInnerProductSpace

lemma norm_U_le (U : Alternating E4 Spinor 1) :
    ‖U‖ ≤ Real.sqrt (energy (fun i => Alternating.to1 U (E4.basis i))) := by
  let T := Alternating.to1 U
  rw [← Alternating.norm_to1]
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  calc
    ‖T x‖ = ‖∑ i, ⟪E4.basis i, x⟫ • T (E4.basis i)‖ := by
      simp_rw [← map_smul T, ← map_sum, E4.basis.sum_repr']
    _ ≤ ∑ i, ‖⟪E4.basis i, x⟫‖ * ‖T (E4.basis i)‖ := by
      simp_rw [← norm_smul]
      exact norm_sum_le ..
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt ..
    _ = _ := by
      rw [E4.basis.sum_sq_norm_inner_right, Real.sqrt_sq (norm_nonneg _), mul_comm]
      rfl

section

private abbrev SpinorOneForm := Alternating E4 Spinor 1
private abbrev RealThreeForm := Alternating E4 ℝ 3

private lemma wedgeR :
    ∃ L : Alternating E4 ℝ 2 →L[ℝ] Alternating E4 ℝ 1 →L[ℝ] RealThreeForm,
      ∀ a b, L a b = Alternating.scalarWedge a b :=
  ⟨Alternating.scalarWedgeL, Alternating.scalarWedgeL_apply⟩

private lemma wedgeC :
    ∃ L : Alternating E4 ℂ 2 →L[ℝ] Alternating E4 ℂ 1 →L[ℝ] Alternating E4 ℂ 3,
      ∀ a b, L a b = Alternating.wedge (ContinuousLinearMap.mul ℝ ℂ) a b :=
  ⟨Alternating.wedgeL _, Alternating.wedgeL_apply _⟩

variable {θ : Spinor → Spinor →L[ℝ] ℝ} {φ : Spinor → ℂ}

private lemma exists_curr_CLMs (hφ : NaturalPhi φ) (hθ : NaturalReal θ)
    (W : Alternating E4 ℝ 2) (H : Alternating E4 ℂ 2) :
    ∃ f g : Spinor × ℝ → SpinorOneForm →L[ℝ] RealThreeForm, Continuous f ∧ Continuous g ∧
      ∀ v h U, f (v,h) U = curr₁ φ W (h • H) v U ∧ g (v,h) U = curr₂ θ W v U := by
  obtain ⟨R, hR⟩ := wedgeR
  obtain ⟨C, hC⟩ := wedgeC
  refine ⟨fun p => (2:ℝ) •
    ((R W).comp (Alternating.mapL (eta p.1)) +
      (Alternating.mapL Complex.reCLM).comp
        ((C (p.2 • H)).comp (Alternating.mapL (tau φ p.1)))),
    fun p => (2:ℝ) • (R W).comp (Alternating.mapL (θ p.1)), ?_, ?_, ?_⟩
  · have ht := (tau_natural hφ).smooth.continuous
    fun_prop
  · have ht := hθ.smooth.continuous
    fun_prop
  · intro v h U
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
      hR, hC]
    exact ⟨rfl, rfl⟩

lemma pull_curr₁ (p : E4 →L[ℝ] E) (W : Alternating E ℝ 2) (H : Alternating E ℂ 2)
    (v : Spinor) (U : Alternating E Spinor 1) :
    Alternating.pull p (curr₁ φ W H v U) =
      curr₁ φ (Alternating.pull p W) (Alternating.pull p H) v (Alternating.pull p U) := by
  simp only [curr₁, rpiece, spinorWedgeTerm, Alternating.pull_smul, Alternating.pull_add, Alternating.pull_map,
    Alternating.pull_scalarWedge, Alternating.pull_wedge]

lemma pull_curr₂ (p : E4 →L[ℝ] E) (W : Alternating E ℝ 2)
    (v : Spinor) (U : Alternating E Spinor 1) :
    Alternating.pull p (curr₂ θ W v U) =
      curr₂ θ (Alternating.pull p W) v (Alternating.pull p U) := by
  simp only [curr₂, rpiece, Alternating.pull_smul, Alternating.pull_map, Alternating.pull_scalarWedge]

def CurrentBound (φ : Spinor → ℂ) (θ : Spinor → Spinor →L[ℝ] ℝ)
    (W₀ : Alternating E4 ℝ 2) (H₀ : Alternating E4 ℂ 2) (M l L C : ℝ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E4 →L[ℝ] E) (U : Alternating E Spinor 1)
    {v : Spinor} {h : ℝ} {W : Alternating E ℝ 2} {H : Alternating E ℂ 2},
    ‖v‖ ≤ M → h ∈ Set.Icc l L →
    Alternating.pull p W = W₀ → Alternating.pull p H = h • H₀ →
    let bound := C * Real.sqrt (energy (fun i => Alternating.to1 U (p (E4.basis i))))
    ‖Alternating.pull p (curr₁ φ W H v U)‖ ≤ bound ∧
    ‖Alternating.pull p (curr₂ θ W v U)‖ ≤ bound

lemma exists_currBound (hφ : NaturalPhi φ) (hθ : NaturalReal θ)
    (W₀ : Alternating E4 ℝ 2) (H₀ : Alternating E4 ℂ 2) (M l L : ℝ) :
    ∃ C, CurrentBound φ θ W₀ H₀ M l L C := by
  obtain ⟨f, g, hf, hg, hfg⟩ := exists_curr_CLMs hφ hθ W₀ H₀
  have hk : IsCompact (Metric.closedBall (0 : Spinor) M ×ˢ Set.Icc l L) :=
    (isCompact_closedBall ..).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hf.prodMk hg).continuousOn
  refine ⟨C, ?_⟩
  intro E _ _ p U v h W H hv hh hW hH
  obtain ⟨bf, bg⟩ := max_le_iff.mp (hC (v,h) ⟨by simpa using hv, hh⟩)
  dsimp only
  rw [pull_curr₁, pull_curr₂, hW, hH, ← (hfg ..).1, ← (hfg v h _).2]
  have aux (T : SpinorOneForm →L[ℝ] RealThreeForm) (ht : ‖T‖ ≤ C) :=
    (T.le_opNorm (Alternating.pull p U)).trans
      (mul_le_mul ht (norm_U_le _) (norm_nonneg _) ((norm_nonneg T).trans ht))
  exact ⟨aux _ bf, aux _ bg⟩

end

end Yamabe.Monopole.Defect.PointwiseIdentity

end

end OAI

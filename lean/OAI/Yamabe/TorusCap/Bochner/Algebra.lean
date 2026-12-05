module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Gauge.DiracRepresentation
public import OAI.Yamabe.TorusCap.Bochner.Definitions
public import OAI.Yamabe.TorusCap.FourierBase
import OAI.Yamabe.Dirac.SymbolAlgebra
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative
import OAI.Yamabe.Monopole.ChiralActionLie

namespace OAI

/-! Frame algebra for the boundary vanishing argument. -/

set_option autoImplicit false

namespace Yamabe.TorusCap.Bochner.KernelIdentity

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

private lemma e4ext {x y : E4} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma j_succ (i j : Fin 3) :
    AntiSelfDual.complexStructure j (E4.basis i.succ) =
      ((if j = i+2 then E4.basis (i+1).succ else 0)
        - (if j = i+1 then E4.basis (i+2).succ else 0))
        - (if j = i then E4.e0 else 0) := by
  fin_cases i <;> fin_cases j
  all_goals simp [AntiSelfDual.complexStructure_zero, AntiSelfDual.complexStructure_one, AntiSelfDual.complexStructure_two]
  all_goals apply e4ext <;> simp

private lemma fst_succ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (i : Fin 3) (a : E4 →L[ℝ] W) :
    ((AntiSelfDual.symbol (E4.basis i.succ) a).1 : Fin 3 → W) =
      Pi.single (i+2) (a (E4.basis (i+1).succ)) - Pi.single (i+1) (a (E4.basis (i+2).succ))
      - Pi.single i (a E4.e0) := by
  funext j
  simp only [AntiSelfDual.symbol_fst, j_succ, map_sub, apply_ite a, map_zero,
    Pi.sub_apply, Pi.single_apply]

open Yamabe Monopole Manifolds Gauge
open scoped RealInnerProductSpace

private theorem sigma_apply (e : E4) (x : ConfigurationFiber) :
    fullSymbol.σ e x = (AntiSelfDual.symbol e x.1, Spinor.cliff e x.2) := rfl

public theorem packEquation_sigma_zero (x : ConfigurationFiber) :
    packEquation (fullSymbol.σ (E4.basis 0) x) = packConfiguration x := by
  rw [sigma_apply, packEquation_apply, packConfiguration_apply, Spinor.cliff_zero, AntiSelfDual.symbol_snd]
  congr 2
  funext i
  rw [AntiSelfDual.symbol_fst, AntiSelfDual.complexStructure_e0]

public theorem packEquation_sigma_succ (i : Fin 3) (x : ConfigurationFiber) :
    packEquation (fullSymbol.σ (E4.basis i.succ) x) = BoundaryFiber.sym i (packConfiguration x) := by
  rw [sigma_apply, packEquation_apply, packConfiguration_apply, AntiSelfDual.symbol_snd, fst_succ]
  refine BoundaryFiber.ext ?_ (TangentialFiber.ext ?_ ?_) <;> simp [TangentialFiber.a_sym]

public theorem packConfiguration_neg_zero (x : EquationFiber) :
    packConfiguration (fullSymbol.ς (E4.basis 0) x) = -packEquation x := by
  rw [← packEquation_sigma_zero, fullSymbol.cliff']
  simp

public theorem packConfiguration_neg_succ (i : Fin 3) (x : EquationFiber) :
    packConfiguration (fullSymbol.ς (E4.basis i.succ) x) = BoundaryFiber.sym i (packEquation x) := by
  have h := congrArg packEquation (fullSymbol.cliff'.polarize (E4.basis 0) (E4.basis i.succ) x)
  rw [map_add, packEquation_sigma_zero, packEquation_sigma_succ, packConfiguration_neg_zero, map_neg] at h
  simpa [← sub_eq_add_neg, sub_eq_zero] using h

public theorem inner_packConfiguration (x y : ConfigurationFiber) :
    ⟪packConfiguration x, packConfiguration y⟫ = fullSymbol.g x y := by
  change _ = AntiSelfDual.sourceGram (Gram.std GaugeAlgebra) x.1 y.1 + ⟪x.2, y.2⟫
  rw [AntiSelfDual.sourceGram_apply, Fin.sum_univ_succ, BoundaryFiber.inner_def, TangentialFiber.inner_eq, ← add_assoc]
  simp [packConfiguration_apply]

private theorem sig0_surjective : Function.Surjective (fullSymbol.σ (E4.basis 0)) :=
  fullSymbol.cliff'.surjective (E4.basis.orthonormal.ne_zero _)

public theorem inner_packEquation (x y : EquationFiber) :
    ⟪packEquation x, packEquation y⟫ = fullSymbol.h x y := by
  obtain ⟨u, rfl⟩ := sig0_surjective x
  obtain ⟨v, rfl⟩ := sig0_surjective y
  rw [packEquation_sigma_zero, packEquation_sigma_zero, inner_packConfiguration, fullSymbol.adj.isometry fullSymbol.cliff]
  simp

private theorem dLie_rot_zero (a : GaugeAlgebra) : SpinGaugeGroup.rotRep.dLie (0, a) = 0 := by
  rw [SpinGaugeGroup.rotRep, SmoothGroupHom.dLie_comp, SpinGaugeGroup.dLie_rot]
  exact map_zero SO4.gl.dLie

public theorem packConfiguration_dLie (a : GaugeAlgebra) (x : ConfigurationFiber) :
    packConfiguration (fullSymbol.ρ.dLie (0, a) x) = BoundaryFiber.ad a (packConfiguration x) := by
  have heq : fullSymbol.ρ =
      (SpinGaugeGroup.rotRep.arrowGL SpinGaugeGroup.adGauge).prodGL SpinGaugeGroup.pos := rfl
  rw [heq, SmoothGroupHom.dLie_prodGL, SpinGaugeGroup.dLie_pos_gauge]
  rw [packConfiguration_apply, packConfiguration_apply]

  have key (e : E4) :
      (SpinGaugeGroup.rotRep.arrowGL SpinGaugeGroup.adGauge).dLie (0, a) x.1 e =
        GaugeAlgebra.bracket a (x.1 e) := by
    rw [SmoothGroupHom.dLie_arrowGL, dLie_rot_zero, zero_apply, map_zero, sub_zero,
      SpinGaugeGroup.dLie_adGauge]
  refine BoundaryFiber.ext ?_ (TangentialFiber.ext (fun i => ?_) ?_)
  · simpa only [BoundaryFiber.normal_ad, BoundaryFiber.normal_mk] using key E4.e0
  · simpa only [BoundaryFiber.tan_ad, BoundaryFiber.tan_mk, TangentialFiber.a_adjoint, TangentialFiber.a_mk]
      using key (E4.basis i.succ)
  · simp

public theorem packEquation_dLie (a : GaugeAlgebra) (x : EquationFiber) :
    packEquation (fullSymbol.τ.dLie (0, a) x) = BoundaryFiber.ad a (packEquation x) := by
  obtain ⟨u, rfl⟩ := sig0_surjective x
  rw [SmoothGroupHom.dLie_link₂ SpinGaugeGroup.rotRep fullSymbol.ρ fullSymbol.τ fullSymbol.σ fullSymbol.sym.equiv]
  rw [dLie_rot_zero, zero_apply, map_zero, zero_apply, zero_add,
    packEquation_sigma_zero, packEquation_sigma_zero, packConfiguration_dLie]

/-!
# Tilted meridian algebra

A vector-valued covector which in one orthonormal frame lies in the 01
plane, and in another lies in the 23 plane, must vanish, provided the
second frame respects axis 0 and the respective first (index 1) axes are
not perpendicular.
-/

open E4

section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem zero_tilted
    (a : E4 →L[ℝ] W) (h2 : a e2 = 0) (h3 : a e3 = 0)
    (h0 : a e0 = 0) (v : E4) (hv : v 1 ≠ 0) (hav : a v = 0) :
    a = 0 := by
  have eqn (x : E4) : x 1 • a e1 = a x := by
    change a (Rn.basis 4 0) = 0 at h0
    change a (Rn.basis 4 2) = 0 at h2
    change a (Rn.basis 4 3) = 0 at h3
    simpa only [map_add, map_smul, Fin.sum_univ_four, h0, h2, h3, smul_zero, add_zero, zero_add]
      using congrArg a (sum_smul_basis x)
  have h1 := (smul_eq_zero.mp ((eqn v).trans hav)).resolve_left hv
  refine ContinuousLinearMap.ext fun x => ?_
  rw [← eqn, h1, smul_zero]
  rfl

/-- Version comparing two covectors a,b in two frames. a vanishes on
the 01-plane, b on its transverse plane. R takes b-frame positions to
a-frame positions. The covectors may additionally differ by a gauge
rotation (the hypothesis compares only their zero-sets). -/
private theorem tilt
    (a b : E4 →L[ℝ] W) (R : E4 ≃L[ℝ] E4)
    (orth : ∀ v w, ⟪R v, R w⟫ = ⟪v, w⟫)
    (r0 : R e0 = e0)
    (r1 : R e1 1 ≠ 0)
    (h : ∀ v, a (R v) = 0 ↔ b v = 0)
    (ha0 : a e0 = 0) (ha1 : a e1 = 0)
    (hb2 : b e2 = 0) (hb3 : b e3 = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    refine zero_tilted b hb2 hb3 ((h e0).mp ?_) (R.symm e1) ?_ ((h _).mp ?_)
    · rw [r0, ha0]
    · have hh : R e1 1 = R.symm e1 1 := by simpa using orth (R.symm e1) e1
      exact hh ▸ r1
    · rw [R.apply_symm_apply, ha1]
  refine ⟨ContinuousLinearMap.ext fun x => ?_, hb⟩
  obtain ⟨v, rfl⟩ := R.surjective x
  exact (h v).mpr (by rw [hb]; rfl)

/-- Reverse-plane analogue of `tilt`. Here no orthogonality needed. -/
private theorem tilt'
    (a b : E4 →L[ℝ] W) (R : E4 ≃L[ℝ] E4)
    (r0 : R e0 = e0)
    (r1 : R e1 1 ≠ 0)
    (h : ∀ v, a (R v) = 0 ↔ b v = 0)
    (ha2 : a e2 = 0) (ha3 : a e3 = 0)
    (hb0 : b e0 = 0) (hb1 : b e1 = 0) :
    a = 0 ∧ b = 0 := by
  have ha : a = 0 :=
    zero_tilted a ha2 ha3 (by rw [← r0]; exact (h _).mpr hb0) _ r1 ((h _).mpr hb1)
  exact ⟨ha, ContinuousLinearMap.ext fun x => (h x).mp (by rw [ha]; rfl)⟩

end

private theorem frame_zeros (k : SpinGaugeGroup) (x : ConfigurationFiber) (v : E4) :
    x.1 (SpinGaugeGroup.rotRep k v) = 0 ↔ ((fullSymbol.ρ k).symm x).1 v = 0 := by
  change _ ↔ (SpinGaugeGroup.adGauge k).symm (x.1 (SpinGaugeGroup.rotRep k v)) = 0
  simp

private theorem packConfiguration_eq_zero (x : ConfigurationFiber)
    (h : (packConfiguration x).tan.spinor = 0) (h' : x.1 = 0) : x = 0 := by
  simp only [packConfiguration_apply, BoundaryFiber.tan_mk, TangentialFiber.v_mk] at h
  exact Prod.ext h' h

/-- The primal parallel value vanishes if cylindrical-frame shorts and spin
vanish, and world-frame disk components vanish. -/
public theorem tilt_packConfiguration
    (k : SpinGaugeGroup) (r0 : SpinGaugeGroup.rotRep k e0 = e0) (r1 : SpinGaugeGroup.rotRep k e1 1 ≠ 0)
    (x : ConfigurationFiber) (h0 : x.1 e0 = 0) (h1 : x.1 e1 = 0)
    (v : BoundaryFiber) (hv : v = packConfiguration ((fullSymbol.ρ k).symm x))
    (hz : v.tan.connection 1 = 0 ∧ v.tan.connection 2 = 0 ∧ v.tan.spinor = 0) :
    x = 0 := by
  subst v
  suffices ((fullSymbol.ρ k).symm x).1 = 0 by
    simpa using packConfiguration_eq_zero _ hz.2.2 this
  simp only [packConfiguration_apply, BoundaryFiber.tan_mk, TangentialFiber.a_mk] at hz
  exact (tilt _ _ _ (fullSymbol.sym.orth k) r0 r1
    (frame_zeros k x) h0 h1 hz.1 hz.2.1).2

private theorem inverse_action_commutes_e0 (k : SpinGaugeGroup) (r0 : SpinGaugeGroup.rotRep k e0 = e0)
    (y : ConfigurationFiber) :
    (fullSymbol.τ k).symm (fullSymbol.σ e0 y) = fullSymbol.σ e0 ((fullSymbol.ρ k).symm y) := by
  apply (fullSymbol.τ k).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ← fullSymbol.sym.equiv, r0,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Dual version: cylindrical-frame normal, axial and spin vanish;
in world frame only disk components can survive under untwist. -/
public theorem tilt_packEquation
    (k : SpinGaugeGroup) (r0 : SpinGaugeGroup.rotRep k e0 = e0) (r1 : SpinGaugeGroup.rotRep k e1 1 ≠ 0)
    (x : EquationFiber) (h2 : x.1.1 1 = 0) (h3 : x.1.1 2 = 0)
    (v : BoundaryFiber) (hv : v = packEquation ((fullSymbol.τ k).symm x))
    (hz : v.normal = 0 ∧ v.tan.connection 0 = 0 ∧ v.tan.spinor = 0) :
    x = 0 := by
  subst v
  obtain ⟨y, rfl⟩ := sig0_surjective x
  rw [inverse_action_commutes_e0 k r0, packEquation_sigma_zero] at hz
  suffices ((fullSymbol.ρ k).symm y).1 = 0 by
    have : y = 0 := by simpa using packConfiguration_eq_zero _ hz.2.2 this
    rw [this, map_zero]
  rw [sigma_apply, AntiSelfDual.symbol_fst, AntiSelfDual.complexStructure_e0] at h2 h3
  simp only [packConfiguration_apply, BoundaryFiber.normal_mk, BoundaryFiber.tan_mk, TangentialFiber.a_mk] at hz
  exact (tilt' _ _ _ r0 r1 (frame_zeros k y) h2 h3 hz.1 hz.2.1).2

end Yamabe.TorusCap.Bochner.KernelIdentity

end OAI

module

public import OAI.Yamabe.TorusCap.Deck.CoverData
public import OAI.Yamabe.Index.SymbolSymmetries
import OAI.Yamabe.Index.SquareCriterion
import OAI.Yamabe.Monopole.SpinGaugeAdjoint

namespace OAI

/-!
# Deck parity by an explicit symbol square root

 The only public result here is
`Yamabe.TorusCap.Deck.Witness.pattern_sq`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.TorusCap.Deck

open Monopole Manifolds Index.GaugeSign
open scoped Quaternion ComplexConjugate Yamabe.NormedInstances

/-! ## Covariance of the formula -/

section Root
variable {R : Type} [Ring R] [Algebra ℝ R]

private def minusOp (h : R) : R := (2⁻¹ : ℝ) • (1 - h)

/-- Candidate square root for the involution h: identity on h-positive, and
the compression of J on h-negative. -/
private def rootOp (j h : R) : R :=
  (2⁻¹ : ℝ) • (1 + h) +
  minusOp h * j * minusOp h

private theorem rootOp_map {j j' h h' u : R}
    (hj : SemiconjBy u j j') (hh : SemiconjBy u h h') :
    SemiconjBy u (rootOp j h) (rootOp j' h') := by
  have one := SemiconjBy.one_right u
  have neg := (one.sub_right hh).smul_right (2⁻¹ : ℝ)
  exact ((one.add_right hh).smul_right _).add_right ((neg.mul_right hj).mul_right neg)

private theorem rootOp_sq_map {j h h' u : R} (hu : IsUnit u)
    (hj : Commute u j) (hh : SemiconjBy u h h')
    (e : rootOp j h ^ 2 = h) :
    rootOp j h' ^ 2 = h' := by
  apply hu.mul_right_cancel
  rw [← ((rootOp_map hj hh).pow_right 2).eq, ← hh.eq, e]

end Root

private def baseLift : CoveringGaugeGroup := CoveringGaugeGroup.mk ![-1, Sp1.i, Sp1.i] 1

private def base : SpinGaugeGroup := SpinGaugeGroup.gauge (GaugeGroup.proj baseLift)

/-! ## The adjoint block

Here and in the matter block, we construct the constant endomorphism,
show that it commutes with the splitting action, then compute the action
of `base` in coordinates to verify the root identity there. -/

section adjoint

/-- Rotate the B, C summands (zero elsewhere). -/
private def jA : GaugeAlgebra →L[ℝ] GaugeAlgebra :=
  (GaugeAlgebra.incl 2).comp (GaugeAlgebra.pr 1) - (GaugeAlgebra.incl 1).comp (GaugeAlgebra.pr 2)

private theorem comm_ad (r : SO4) (v : GaugeAlgebra) :
    SpinGaugeGroup.adGauge (SpinGaugeGroup.split r) (jA v) = jA (SpinGaugeGroup.adGauge (SpinGaugeGroup.split r) v) := by
  obtain ⟨s, rfl⟩ := Spin4.surjective_rot r
  rw [SpinGaugeGroup.split_rot, SpinGaugeGroup.adGauge_proj]
  simp [jA, CoveringGaugeGroup.ad_incl_vec]

private def hA : GaugeAlgebra →L[ℝ] GaugeAlgebra :=
  (SpinGaugeGroup.adGauge base).toContinuousLinearMap

private theorem hA_inl (v : GaugeAlgebra) (n a : Fin 3) :
    hA v (.inl (n, a)) =
      if n = 0 ∨ a = 0 then v (.inl (n, a)) else -v (.inl (n, a)) := by
  have hi (x : ImaginaryQuaternion) (b : Fin 3) :
      Sp1.ad Sp1.i x b = if b = 0 then x b else -x b := by
    fin_cases b <;> simp [Sp1.ad_apply]
  have hz (x : ImaginaryQuaternion) : Sp1.ad (-1) x = x :=
    (Sp1.ad_eq_iff ..).mpr (by simp)
  rw [← GaugeAlgebra.pr_apply]
  simp only [hA, base, baseLift, SpinGaugeGroup.adGauge_gauge, GaugeGroup.ad_proj]
  fin_cases n <;> simp [-GaugeAlgebra.pr_apply, hi, hz] <;> simp

private theorem hA_inr (v : GaugeAlgebra) :
    hA v (.inr ()) = v (.inr ()) := SpinGaugeGroup.last_adGauge _ _

private theorem minusA_inl (v : GaugeAlgebra) (n a : Fin 3) :
    minusOp hA v (.inl (n, a)) =
      if n = 0 ∨ a = 0 then 0 else v (.inl (n, a)) := by
  simp [minusOp, hA_inl]
  split <;> ring

private theorem minusA_inr (v : GaugeAlgebra) :
    minusOp hA v (.inr ()) = 0 := by simp [minusOp, hA_inr]

private theorem rootA_inl (v : GaugeAlgebra) (n a : Fin 3) :
    rootOp jA hA v (.inl (n, a)) =
      if n = 0 ∨ a = 0 then v (.inl (n, a))
      else if n = 1 then -v (.inl (2, a)) else v (.inl (1, a)) := by
  simp [rootOp, minusA_inl, hA_inl, jA]
  fin_cases n <;> by_cases ha : a = 0 <;> simp [ha] <;> ring

private theorem rootA_inr (v : GaugeAlgebra) :
    rootOp jA hA v (.inr ()) = v (.inr ()) := by
  simp [rootOp, minusA_inr, hA_inr]
  ring

private theorem rootA_sq :
    rootOp jA hA ^ 2 = hA := by
  ext v i
  rw [sq, mul_apply_eq_comp]
  rcases i with ⟨n, a⟩ | ⟨⟩
  · fin_cases n <;> by_cases ha : a = 0 <;> simp [rootA_inl, hA_inl, ha]
  · rw [rootA_inr, rootA_inr, hA_inr]

end adjoint

/-! ## The matter block -/

section matter

private def phase : Fin 2 → ℂ := ![Complex.I, -Complex.I]

private theorem phase_mul_self (d : Fin 2) : phase d * phase d = -1 := by
  fin_cases d <;> simp [phase]

private def jCoeff (v : Spinor) : Weight → ℂ
  | .inl (a, b, c) => v (.inl (b, c, a)) - v (.inl (c, a, b))
  | .inr (a, b, d) => phase d * v (.inr (a, b, d))

/-- On the trilinear summand: cyclic rotation minus its inverse.
On the charged summand: infinitesimal D-action. -/
private def jM : Spinor →L[ℝ] Spinor :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => Spinor.mk (jCoeff v)
    map_add' := by
      intro v w
      apply Spinor.ext; rintro (⟨a, b, c⟩ | ⟨a, b, d⟩) <;> simp [jCoeff] <;> ring
    map_smul' := by
      intro r v
      apply Spinor.ext; rintro (⟨a, b, c⟩ | ⟨a, b, d⟩) <;> simp [jCoeff] <;> ring
  }

private theorem jM_coeff (v : Spinor) (i : Weight) : jM v i = jCoeff v i :=
  Spinor.mk_apply _ _

private theorem comm_scalar (q : ℍ) (v : Spinor) :
    jM (Spinor.scalar q v) = Spinor.scalar q (jM v) := by
  have sm (z : ℂ) (w : Spinor) : jM (z • w) = z • jM w := by
    apply Spinor.ext; rintro (⟨a, b, c⟩ | ⟨a, b, d⟩) <;> simp [jM_coeff, jCoeff] <;> ring
  have jq : jM (Spinor.j v) = Spinor.j (jM v) := by
    apply Spinor.ext; rintro (⟨a, b, c⟩ | ⟨a, b, d⟩)
    · simp [jM_coeff, jCoeff, Weight.flip, Spinor.jSign]; ring
    · fin_cases d <;> simp [jM_coeff, jCoeff, Weight.flip, Spinor.jSign, phase] <;> ring
  simp [Spinor.scalar_def, sm, jq]

/-- Rotate three nested sums. -/
private theorem sum_rot {ι : Type} [Fintype ι] (f : ι → ι → ι → ℂ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem comm_diag (p : Sp1) (v : Spinor) :
    Spinor.gaugeLift (CoveringGaugeGroup.mk (fun _ => p) 1) (jM v) =
      jM (Spinor.gaugeLift (CoveringGaugeGroup.mk (fun _ => p) 1) v) := by
  apply Spinor.ext; rintro (⟨a, b, c⟩ | ⟨a, b, d⟩)
  · simp only [jM_coeff, jCoeff, Spinor.gaugeLift_inl, CoveringGaugeGroup.pr_mk, mul_sub,
      Finset.sum_sub_distrib]
    congr 1
    · rw [sum_rot]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      ac_rfl
    · rw [sum_rot, sum_rot]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      ac_rfl
  · simp only [jM_coeff, jCoeff, Spinor.gaugeLift_inr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => mul_left_comm ..

private theorem comm_pos (r : SO4) (v : Spinor) :
    SpinGaugeGroup.pos (SpinGaugeGroup.split r) (jM v) = jM (SpinGaugeGroup.pos (SpinGaugeGroup.split r) v) := by
  obtain ⟨s, rfl⟩ := Spin4.surjective_rot r
  rw [SpinGaugeGroup.split_rot]
  simp only [SpinGaugeGroup.pos_proj_apply, Spinor.gauge_proj, Spinor.spin_def, comm_scalar, comm_diag]

private def hM : Spinor →L[ℝ] Spinor :=
  (SpinGaugeGroup.pos base).toContinuousLinearMap

private theorem hM_lift (v : Spinor) :
    hM v = Spinor.gaugeLift baseLift v := by
  simp [hM, base, SpinGaugeGroup.pos_gauge, Spinor.gauge_proj]

private theorem mat_sign (a i : Fin 2) :
    Sp1.mat (-1) a i = if a = i then -1 else 0 := by
  fin_cases a <;> fin_cases i <;> simp

private theorem mat_i (a i : Fin 2) :
    Sp1.mat Sp1.i a i = if a = i then phase a else 0 := by
  fin_cases a <;> fin_cases i <;> simp [phase]

private theorem square_i (b j : Fin 3) :
    Spinor.square (Sp1.mat Sp1.i) b j =
      if b = j then (if b = 1 then 1 else -1) else 0 := by
  fin_cases b <;> fin_cases j <;> simp [Spinor.square]

private theorem hM_inl (v : Spinor) (a b c : Fin 2) :
    hM v (.inl (a, b, c)) =
      if b = c then v (.inl (a, b, c)) else -v (.inl (a, b, c)) := by
  rw [hM_lift, Spinor.gaugeLift_inl]
  simp [-Fin.sum_univ_two, baseLift, mat_sign, mat_i]
  fin_cases b <;> fin_cases c <;> simp [phase]

private theorem hM_inr (v : Spinor) (a : Fin 2) (b : Fin 3) (d : Fin 2) :
    hM v (.inr (a, b, d)) =
      if b = 1 then -v (.inr (a, b, d)) else v (.inr (a, b, d)) := by
  have hd : Spinor.diagEntry 1 d = 1 := by fin_cases d <;> simp [Spinor.diagEntry]
  rw [hM_lift, Spinor.gaugeLift_inr]
  simp [-Fin.sum_univ_two, baseLift, mat_sign, square_i, hd]

private theorem minusM_inl (v : Spinor) (a b c : Fin 2) :
    minusOp hM v (.inl (a, b, c)) =
      if b = c then 0 else v (.inl (a, b, c)) := by
  simp [minusOp, hM_inl]
  split <;> ring

private theorem minusM_inr (v : Spinor) (a : Fin 2) (b : Fin 3) (d : Fin 2) :
    minusOp hM v (.inr (a, b, d)) =
      if b = 1 then v (.inr (a, b, d)) else 0 := by
  simp [minusOp, hM_inr]
  split <;> ring

private theorem rootM_inl (v : Spinor) (a b c : Fin 2) :
    rootOp jM hM v (.inl (a, b, c)) =
      if b = c then v (.inl (a, b, c))
      else if a = b then v (.inl (a, c, b)) else -v (.inl (a, c, b)) := by
  simp [rootOp, minusM_inl, hM_inl, jM_coeff, jCoeff]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> ring

private theorem rootM_inr (v : Spinor) (a : Fin 2) (b : Fin 3) (d : Fin 2) :
    rootOp jM hM v (.inr (a, b, d)) =
      if b = 1 then phase d * v (.inr (a, b, d)) else v (.inr (a, b, d)) := by
  simp [rootOp, minusM_inr, hM_inr, jM_coeff, jCoeff]
  split <;> ring

private theorem rootM_sq : rootOp jM hM ^ 2 = hM := by
  ext v i : 2
  rw [sq, mul_apply_eq_comp]
  rcases i with ⟨a, b, c⟩ | ⟨a, b, d⟩
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [rootM_inl, hM_inl]
  · by_cases hb : b = 1 <;> simp [rootM_inr, hM_inr, hb, ← mul_assoc, phase_mul_self]

end matter

/-! ## Assembly over the base -/

private def J : SymbolAction := (jA, jM)

private theorem root_sq (r : SO4) :
    let s := SpinGaugeGroup.split r
    let g := fiberAction (s * base * s⁻¹)
    rootOp J g ^ 2 = g := by
  apply rootOp_sq_map (u := fiberAction (SpinGaugeGroup.split r)) (h := fiberAction base)
  · exact (Group.isUnit _).map _
  · exact Prod.ext (ContinuousLinearMap.ext (comm_ad r)) (ContinuousLinearMap.ext (comm_pos r))
  · exact (SemiconjBy.conj_mk _ _).map fiberAction
  · exact Prod.ext rootA_sq rootM_sq

variable {X : Type} [TopologicalSpace X] [Space X]

private theorem const_end {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : VectorBundle X E} {j : E →L[ℝ] E}
    (hj : ∀ x y v, V.frame x y (j v) = j (V.frame x y v)) :
    (V.hom V).SmoothSection ⊤ fun _ => j := by
  intro x
  have hc (y : X) : ((V.hom V).frame x y).symm j = j := by
    apply ContinuousLinearMap.ext
    intro v
    change (V.frame x y).symm (j (V.frame x y v)) = _
    rw [← hj, ContinuousLinearEquiv.symm_apply_apply]
  unfold Bundle.SmoothSectionAt Bundle.SmoothSectionWithin
  simp only [hc]
  exact smoothWithin_const

private theorem pattern_const (P : Bundle X SO4) :
    IsSymbolSymmetry (P.push SpinGaugeGroup.split) (fun _ => J) where
  ga := const_end fun x y => comm_ad (P.frame x y)
  plus := const_end fun x y => comm_pos (P.frame x y)
  comm _ q := ContinuousLinearMap.ext (comm_scalar q)

private theorem pattern_root {B : Bundle X SpinGaugeGroup} {j k : X → SymbolAction}
    (hj : IsSymbolSymmetry B j) (hk : IsSymbolSymmetry B k) :
    IsSymbolSymmetry B (rootOp j k) := by
  have pos := (IsSymbolSymmetry.one.add hk).smul (2⁻¹ : ℝ)
  have neg := (IsSymbolSymmetry.one.sub hk).smul (2⁻¹ : ℝ)
  exact pos.add ((neg.mul hj).mul neg)

/-- SymbolAction-square certificate for a deck gauge in the initial filling.

Consequently the gauge contributes no orientation sign (via symbol sign theory). -/
public theorem Witness.pattern_sq {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup}
    {h : X → SpinGaugeGroup}
    (hw : Witness P B h)
    (hg : B.Gauge B ⊤ h) :
    ∃ p, IsSymbolSymmetry B p ∧ p ^ 2 = sectionAction h := by
  obtain ⟨hp, hc⟩ := hw
  subst B
  refine ⟨_, pattern_root (pattern_const P) (isSymbolSymmetry_sectionAction hg), funext fun x => ?_⟩
  change rootOp J (fiberAction (h x)) ^ 2 = fiberAction (h x)
  obtain ⟨r, hr⟩ := hc x
  rw [hr]
  exact root_sq r

end Yamabe.TorusCap.Deck

end

end OAI

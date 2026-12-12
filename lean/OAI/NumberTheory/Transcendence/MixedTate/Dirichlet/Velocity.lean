module

public import OAI.NumberTheory.Transcendence.MixedTate.ArchVelocity
public import OAI.NumberTheory.Transcendence.MixedTate.MZVPaths

/-!
# Absolute velocities on polylog values

For any integer k≥2, construct a family of derivations annihilating
one-motive periods and all giving the same velocity on multiple
zeta values, yet acting explicitly on all depth-one polylog values
at roots of unity. The variation via conjugation is important:
this lets us do character analysis directly on derivative values,
without needing to establish a large-dimensional motivic group
for a system containing all fields involved.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Matrix Curves Groups MumfordTate Hoffman
open scoped ComplexConjugate

namespace Paths

private lemma step_formula (d : ℕ) (y : ℂ) (D : CDer)
    (h : (TMatrix.step d y).toSys.velocity D =
      ((TMatrix.step d y).toSys.wtInf id).map conj) :
    ((TMatrix.step d y).toSys.velocityR D) 0 1 =
      2 * (d+1 : ℂ) * (y - (-1 : ℂ)^(d+1) * conj y) := by
  let t := tatePeriod^(d+1)
  have ht : t ≠ 0 := pow_ne_zero _ tatePeriod_ne_zero
  have he : ((TMatrix.step d y).P⁻¹).val = !![t⁻¹,-y*t⁻¹; 0,1] := by
    have hmul : !![t⁻¹,-y*t⁻¹; 0,1] * (TMatrix.step d y).P.val = 1 := by
      change _ * !![t,y; 0,1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht]
      ring
    rw [← one_mul ((TMatrix.step d y).P⁻¹).val, ← hmul, mul_assoc, Units.mul_inv, mul_one]
  have hc : conj t = (-1 : ℂ)^(d+1) * t := by
    unfold t; rw [map_pow, conj_tatePeriod, neg_pow]
  have hci : (conj t)⁻¹ = (-1 : ℂ)^(d+1) * t⁻¹ := by
    rw [hc, mul_inv, ← inv_pow, inv_neg, inv_one]
  let w : ℂ := -2 * (d+1 : ℂ)
  have ewt : (TMatrix.step d y).toSys.wtInf id =
      !![w,t⁻¹*w*y; 0,0] := by
    rw [TMatrix.wtInf_eq, he, TMatrix.step_deg,
      show (TMatrix.step d y).P.val = !![t,y; 0,1] from rfl]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [w]
    field_simp
  have ew : conj w = w := by simp [w,map_ofNat]
  rw [← RSys.dR_velocity, h, RSys.dR, ewt, TMatrix.toSys_P, he,
    show (TMatrix.step d y).P.val = !![t,y; 0,1] from rfl]
  simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two]
  simp [hci, ew]
  unfold w
  field_simp
  ring


private lemma shifted {x y : ℂ} {d k : ℕ} (hk : 2 ≤ k) {D E : CDer}
    (eq : (TMatrix.step d x).toSys.velocityR E = shiftPart (TMatrix.step d y).deg
      (TMatrix.step d y).deg k ((TMatrix.step d y).toSys.velocityR D))
    (h : (TMatrix.step d y).toSys.velocity D =
      ((TMatrix.step d y).toSys.wtInf id).map conj) :
    E x = if d+1=k then 2 * (d+1 : ℂ) * (y - (-1 : ℂ)^(d+1) * conj y) else 0 := by
  change (TMatrix.step d x).toSys.P.val.map E 0 1 = _
  rw [← RSys.velocityR_mul_P, eq, Matrix.mul_apply,
    Fin.sum_univ_two, shiftPart_apply, shiftPart_apply]
  rw [sub_self, ite_eq_right (by omega), zero_mul, zero_add, step_formula _ _ _ h,
    show (TMatrix.step d x).toSys.P 1 1 = 1 by rfl, mul_one]
  simp only [TMatrix.step_deg, cons_val_zero, cons_val_one, sub_zero]
  have : ((d : ℤ) + 1 = (k:ℤ)) ↔ d+1=k := by omega
  simp only [this]

end Paths

/-- A family of derivations for weight k, indexed by all automorphisms. -/
structure PolylogVelocity (k : ℕ) (V : GalC → CDer) : Prop where
  one (σ) : F1 ≤ (V σ).constField
  mzv (σ τ) : mzvField ≤ (V σ - V τ).constField
  formula (σ : GalC) (d : ℕ) {ξ η : ℂˣ} (he : σ ξ = η)
      (hq : ξ.val ∈ qbar) (ho : IsOfFinOrder ξ) :
    V σ (pathLi d ξ) =
      if d+1 = k then 2 * (d+1 : ℂ) *
        (pathLi d η - (-1 : ℂ)^(d+1) * conj (pathLi d η)) else 0

@[expose] def PolylogVelocityTheorem : Prop :=
  ∀ k, 2 ≤ k → ∃ V, PolylogVelocity k V

theorem PolylogVelocityTheorem.assemblyStep [FreeLine] [GeometricGeneric] [HComparisonTheorem]
    (hs : ShortF1) (hp : PathConjugates) (hr : Hoffman.Realization) :
    PolylogVelocityTheorem := by
  intro k hk
  obtain ⟨D,hD⟩ := geometric_generic.velocity_map_weight
    (AddMonoidHom.toRatLinearMap (starRingEnd ℂ).toAddMonoidHom)
  obtain ⟨V,hV⟩ := Classical.axiomOfChoice (fun σ => velocity_bridge_tate σ (k := (k:ℤ)) (by omega) D)
  refine ⟨V, fun σ => le_trans hs (hV σ).1, fun σ τ => ?_, ?_⟩
  · refine Paths.mzvField_le hr _ (fun n => ?_)
    refine ((liMatrix 1 n).toSys.velocityR_zero_iff _).mp ?_
    simp only [map_sub, sub_eq_zero]
    exact ((hV σ).2 rfl (Paths.liMatrix_match hp σ n)).trans
      ((hV τ).2 rfl (Paths.liMatrix_match hp τ n)).symm
  · intro σ d ξ η he hq ho
    have hm := Paths.pathLi_match hp he hq ho d
    exact Paths.shifted hk ((hV σ).2
      ((TMatrix.step_deg d (pathLi d ξ)).trans (TMatrix.step_deg d (pathLi d η)).symm) hm) (hD hm.snd)

end OAI.NumberTheory.Transcendence.MixedTate

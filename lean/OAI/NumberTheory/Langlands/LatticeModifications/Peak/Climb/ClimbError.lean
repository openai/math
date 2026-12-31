module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb.ClimbBudget

/-!
# Symbolic cost of high vertical derivatives

Replace pure vertical symbol power by a perturbed block.
This block is divisible by the certificate, so annihilates charges.
The remaining symbol's cost is proportional to aperture/height.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
open Lab Collapse MvPolynomial

/-- Cost constant before small factor. -/
def error (c μ : ℝ) (k : ℕ) : ℝ := k * (2*(μ+(1+c)))^k

variable {ι I : Type} [Finite ι]

lemma dvd_op_smul (v : ι → ℝ) (a : ℝ) : op v ∣ op (a • v) := by
  rw [op_smul, Algebra.smul_def]
  exact dvd_mul_left ..

lemma dvd_panel_smul (r : ℕ) (u v : ι → ℝ) (a : ℝ) :
    AG.Tangent.poly r (op u) (op v) ∣ AG.Tangent.poly r (op (a • u)) (op (a • v)) := by
  rw [op_smul, op_smul, Algebra.smul_def, Algebra.smul_def, panel_mul]
  exact dvd_mul_left ..

variable {p : Route Bool ι} {L : Lab ι} {W : Venue L}
  {d k : ℕ} {c μ t h : ℝ} {y : ι → ℝ}

theorem Cert.error_symbol (cert : Cert p W d c μ)
    (hc : 0 < c) (hm : 0 < μ) (b : Budget L p y t h) (hk : d < k) :
    ∃ E, Cost (wallet L y) k E ((t/h) * error c μ k) ∧
      ∀ X, Euler.diff (op ((-t) • vert p)^k) (W.P.χ X) = Euler.diff E (W.P.χ X) := by
  obtain ⟨I,s,r,u,rd,fit,zero⟩ := cert
  obtain ⟨m,hm',rfl⟩ : ∃ m : ℕ, 0 < m ∧ k = m + d := ⟨k-d, by omega, by omega⟩
  let A := op (ξ p c) * ∏ i ∈ s, AG.Tangent.poly (r i) (op (u i)) (op (ξ p c))
  let B := op ((-t) • ξ p c)^m *
    ∏ i ∈ s, AG.Tangent.poly (r i) (op ((-t) • u i)) (op ((-t) • ξ p c))
  refine ⟨op ((-t) • vert p)^(m+d) - B, ?_, fun X => ?_⟩
  · exact (Perturb.block (div_pos b.pos (b.pos.trans_le b.small)).le rd hm.le
      (b.vertical hc) (fun i hi => b.horizontal hm (fit i hi)) m).error
  · have dv : A ∣ B := mul_dvd_mul
      ((dvd_op_smul ..).trans (dvd_pow_self _ hm'.ne'))
      (Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => dvd_panel_smul ..))
    obtain ⟨q,hq⟩ := dv
    have z : Euler.diff A (W.P.χ X) = 0 := zero X
    rw [map_sub, LinearMap.sub_apply, hq, mul_comm A, Euler.diff_mul, z, map_zero, sub_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb

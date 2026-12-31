module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb.ClimbError
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb.ClimbSlice
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateAPI
import OAI.NumberTheory.Langlands.Euler.Taylor
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.BenchFare

/-! Uniform probe coefficient bounds from cost estimates. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
open Lab Collapse MvPolynomial Podium

variable {ι : Type} [Finite ι] {L : Lab ι} {W : Venue L} {D : ℕ}

lemma cost_bound [RateTheorem] (b : W.P.Bench D)
    {z : ι → ℂ} (hz : z ∈ L.ctube)
    {A : MvPolynomial ι ℂ} {k : ℕ} {s c : ℝ} (hs : 0 < s)
    (h : Cost (wallet L (im z)) k A (s*c)) (X : W.C.Obj) :
    ‖eval (-z) (Euler.diff A (W.P.χ X))‖ ≤ rate D k c 0 0 * s * (W.P.fare z X).m := by
  have h' := h.smul (s:ℂ)⁻¹
  rw [norm_inv, Complex.norm_of_nonneg hs.le, inv_mul_cancel_left₀ hs.ne'] at h'
  have bound := (rate_good D k c 0 0).leaf b h' hz le_rfl one_pos
    (fun _ hy => by rw [one_smul]; exact hy)
    (x := -z) (by simpa using L.nn_zero.fitsC_zero) X
  rw [map_smul, LinearMap.smul_apply, ← aeval_eq_eval, map_smul, aeval_eq_eval, norm_smul,
    norm_inv,
    Complex.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs, one_pow, div_one] at bound
  rw [mul_comm _ s,mul_assoc]
  exact bound

def total (D : ℕ) (c μ : ℝ) := ∑ k ∈ Finset.range (D+1), rate D k (error c μ k) 0 0

lemma total_nonneg (D : ℕ) (c μ : ℝ) : 0 ≤ total D c μ :=
  Finset.sum_nonneg fun _ _ => rate_nonneg ..

variable {p : Route Bool ι} {d : ℕ} {c μ : ℝ}

theorem Cert.cheap [RateTheorem] (cert : Cert p W d c μ)
    (hc : 0 < c) (hm : 0 < μ) (b : W.P.Bench D) (safe : p.Safe (orthant Bool) L) :
    Cheap W p d (total D c μ) := by
  intro z w hz hw small X k hk
  have h := safe.maps_closed ((orthant Bool).tube_subset_ctube (pos_tube hz hw))
  have f := (b.fare_basic h X).nonneg
  rcases lt_or_ge D k with lt|le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_probe b _ _ _).trans_lt lt), norm_zero]
    exact mul_nonneg (mul_nonneg (total_nonneg ..) (by positivity)) f
  obtain ⟨A,cost,e⟩ := cert.error_symbol hc hm
    (budget (z := z) safe hw (small.trans (by linarith))) hk
  rw [probe, Euler.coeff_line, ← op, e, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    ((cost_bound b h (div_pos hw hz) cost X).trans ?_)
  · rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast k.factorial_pos)
  · gcongr
    apply Finset.single_le_sum (f := fun k => rate D k (error c μ k) 0 0)
      (fun _ _ => rate_nonneg ..)
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr le)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb

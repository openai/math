module

public import OAI.NumberTheory.ShaAV.NN.Generic
public import OAI.NumberTheory.ShaAV.NN.Axes

/-!
# Witness of growth along a line

Apply the restriction lemma to a family independent over polynomials,
times the first `k` powers of one of the variables. Taking `k` large enough
gives a single line along which the dimension in some degree is high.
This finite-degree witness will be sufficient even for controlling
reductions, where it would be less easy to spread independence over the
full polynomial ring.
-/

public section
set_option autoImplicit false

namespace SAV.NN

open MvPowerSeries

variable {σ K ι : Type*} [Field K]

theorem Independent.homogeneousIndependent {e : ℕ} {f : Fin e → MvPowerSeries σ K}
    (hf : Independent (axes σ K) f) (z : σ) (k : ℕ) :
    HomogeneousIndependent (fun i : Fin e × Fin k => X z ^ i.2.val * f i.1) := by
  intro d P hP hs
  let Q (i : Fin e) (j : Fin k) := P (i, j) * MvPolynomial.X z ^ j.val
  have hQ (i : Fin e) (j : Fin k) : (Q i j).IsHomogeneous (d + j.val) := by
    apply (hP (i, j)).mul
    exact MvPolynomial.isHomogeneous_X_pow _ _
  have hmem (i : Fin e) :
      ∑ j, (Q i j : MvPowerSeries σ K) ∈ axes σ K ^ (d + k) := by
    apply Submodule.sum_mem
    intro j _
    exact pow_le_pow_right' (a := axes σ K) (Submodule.one_le.mpr one_mem_axes)
      (Nat.add_le_add_left j.isLt.le d) (coe_mem_axes_pow (hQ i j))

  rintro ⟨i, j⟩
  have hzero : ∑ j, Q i j = 0 := by
    rw [← MvPolynomial.coe_eq_zero_iff, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      map_sum]
    simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    apply hf (d + k) _ hmem _ i
    rw [Fintype.sum_prod_type] at hs
    simpa only [Q, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X,
      Finset.sum_mul, mul_assoc] using hs
  have h : Q i j = 0 := by
    have := congrArg (MvPolynomial.homogeneousComponent (d + j.val)) hzero
    rw [map_sum, map_zero, Finset.sum_eq_single j] at this
    · rwa [MvPolynomial.homogeneousComponent_eq_self (hQ i j)] at this
    · intro j' _ hne
      rw [MvPolynomial.homogeneousComponent_of_mem (hQ i j'), if_neg]
      exact fun he => hne (Fin.ext (Nat.add_left_cancel he.symm))
    · exact fun h => (h (Finset.mem_univ _)).elim
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (MvPolynomial.X_ne_zero _))

/-- If `f` is an independent family, get one line with a witness of growth
compatible only with slope at least `e` (cf. the gap argument). -/
theorem exists_line_witness [Finite σ] (z : σ) {δ : ι → MvPowerSeries σ K}
    {c e : ℕ} (r : Rec (axes σ K) (space δ) c)
    {f : Fin e → MvPowerSeries σ K} (hf : ∀ i, f i ∈ space δ ^ c)
    (hi : Independent (axes σ K) f)
    (F : Subfield K) [Infinite F] :
    ∃ (a : σ → K) (N : ℕ), (∀ i, a i ∈ F) ∧ a z = 1 ∧
      e * N + 1 < Module.finrank K ↥(space (line a ∘ δ) ^ N) + N := by
  let k := e * c + 2
  obtain ⟨a, ha, hz, h⟩ :=
    (hi.homogeneousIndependent z k).exists_direction F z
  refine ⟨a, k + c, ha, hz, ?_⟩
  rw [← map_space, ← Submodule.map_pow]
  apply lt_of_lt_of_le (b := e * k + (k + c))
  · rw [Nat.mul_add]
    dsimp only [k]
    omega
  apply Nat.add_le_add_right
  haveI := r.finite_pow (k + c)
  rw [show e * k = Fintype.card (Fin e × Fin k) by simp, ← finrank_span_eq_card h]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  refine ⟨X z ^ j.val * f i, ?_, rfl⟩
  rw [pow_add]
  refine Submodule.mul_mem_mul (r.mono j.isLt.le ?_) (hf i)
  exact (space δ).pow_mem_pow (r.le (X_mem_axes z)) _

end SAV.NN

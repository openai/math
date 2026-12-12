module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Matrix

/-- Equally spaced circle samples. -/
def sample {n : ℕ} (j : Fin n) : Circle :=
  Circle.exp (2 * Real.pi * j.val / n)

/-- Unitary transform, from samples to modes. -/
def dft (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((sample j : ℂ) ^ i.val)⁻¹ / (Real.sqrt n : ℂ)

variable {n : ℕ}

lemma coe_sample (j : Fin n) :
    (sample j : ℂ) = Complex.exp (2 * Real.pi * Complex.I / n) ^ j.val := by
  rw [sample, Circle.coe_exp, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma sample_injective : Function.Injective (@sample n) := by
  intro i j h
  apply Fin.ext
  apply (Complex.isPrimitiveRoot_exp n j.pos.ne').pow_inj i.isLt j.isLt
  rw [← coe_sample i, ← coe_sample j, h]

lemma coe_sample_pow (j : Fin n) : (sample j : ℂ) ^ n = 1 := by
  rw [coe_sample, pow_right_comm, (Complex.isPrimitiveRoot_exp n j.pos.ne').pow_eq_one,
      one_pow]

lemma sample_pow (j : Fin n) : sample j ^ n = 1 := Subtype.ext (coe_sample_pow j)

lemma dft_apply (i j : Fin n) :
    dft n i j = ((sample j : ℂ) ^ i.val)⁻¹ / (Real.sqrt n : ℂ) := rfl

lemma dft_conjTranspose_apply (j i : Fin n) :
    (dft n)ᴴ j i = (sample j : ℂ) ^ i.val / (Real.sqrt n : ℂ) := by
  rw [conjTranspose_apply, dft_apply]
  simp [← Circle.coe_inv_eq_conj]

lemma norm_dft_apply_le (i j : Fin n) : ‖dft n i j‖ ≤ 1 := by
  simp [dft_apply, abs_of_nonneg]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n from j.pos)))

lemma norm_dft_conjTranspose_apply_le (j i : Fin n) : ‖(dft n)ᴴ j i‖ ≤ 1 := by
  simpa using norm_dft_apply_le i j

lemma dft_conjTranspose_mul (n : ℕ) : (dft n)ᴴ * dft n = 1 := by
  ext i j
  rw [mul_apply, one_apply]
  have hn := i.pos
  have hsq : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  simp_rw [dft_conjTranspose_apply, dft_apply, div_mul_div_comm, hsq, ← div_eq_mul_inv,
    ← div_pow, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => _ ^ k)]
  split
  next h =>
    subst j
    rw [div_self (Circle.coe_ne_zero _)]
    simp [hn.ne']
  next h =>
    rw [geom_sum_eq, div_pow, coe_sample_pow, coe_sample_pow, div_one, sub_self,
        zero_div, zero_div]
    exact fun e => h (sample_injective (Subtype.ext
      ((div_eq_one_iff_eq (Circle.coe_ne_zero _)).mp e)))

lemma dft_mul_conjTranspose (n : ℕ) : dft n * (dft n)ᴴ = 1 :=
  mul_eq_one_comm.mpr (dft_conjTranspose_mul n)

lemma dft_add (i k j : Fin n) :
    dft n (i + k) j = dft n i j * ((sample j : ℂ) ^ k.val)⁻¹ := by
  rw [dft_apply, dft_apply, Fin.val_add, ← pow_eq_pow_mod _ (coe_sample_pow j), pow_add]
  ring

lemma dft_mul_pow_add (i j k : Fin n) :
    dft n (i + k) j * (sample j : ℂ) ^ k.val = dft n i j := by
  rw [dft_add, inv_mul_cancel_right₀ (pow_ne_zero _ (Circle.coe_ne_zero _))]

lemma dft_mul_pow (i j k : Fin n) [NeZero n] :
    dft n i j * (sample j : ℂ) ^ k.val = dft n (i - k) j := by
  simpa using dft_mul_pow_add (i - k) j k

lemma dft_mul_diag_pow [NeZero n] (k : ℕ) :
    dft n * diagonal (fun j => (sample j : ℂ) ^ k) =
    (dft n).submatrix (fun i => i - (Fin.ofNat n k)) id := by
  ext i j
  rw [mul_diagonal, submatrix_apply, id_eq, ← dft_mul_pow, Fin.val_ofNat,
      ← pow_eq_pow_mod _ (coe_sample_pow j)]

lemma dft_mul_diag_pow_mul_conjTranspose [NeZero n] (k : ℕ) :
    dft n * diagonal (fun j => (sample j : ℂ) ^ k) * (dft n)ᴴ =
    Matrix.of fun i j => if i - (Fin.ofNat n k) = j then 1 else 0 := by
  rw [dft_mul_diag_pow]
  ext i j
  exact congrArg (fun M => M (i - (Fin.ofNat n k)) j) (dft_mul_conjTranspose n)

lemma sample_add (i j : Fin n) : sample (i + j) = sample i * sample j := by
  apply Subtype.ext
  rw [Circle.coe_mul, coe_sample, coe_sample, coe_sample, Fin.val_add,
      ← pow_eq_pow_mod _ (Complex.isPrimitiveRoot_exp n j.pos.ne').pow_eq_one, pow_add]

open Set Filter Topology

lemma rot_dist (a b c : Circle) : dist (a * b) (a * c) = dist b c := by
  change dist ((a : ℂ) * b) ((a : ℂ) * c) = dist (b : ℂ) c
  rw [dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul, dist_eq_norm]

/-! ## Circle geometry -/

private def late (i : Fin n) (t : ℝ) : Circle :=
  sample i * Circle.exp (t / n)

private lemma late_bound (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    dist (sample i) (late i t) ≤ 8/n := by
  calc
    _ = dist (Circle.exp (t / n)) 1 := by
      rw [← rot_dist (sample i) (Circle.exp _) 1, mul_one, dist_comm]
      rfl
    _ ≤ ‖t / (n : ℝ)‖ := by
      change dist (_ : ℂ) (1 : ℂ) ≤ _
      rw [Circle.coe_exp, dist_eq_norm, mul_comm]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ ≤ 8 / n := by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.1 (by positivity))]
      gcongr
      exact ht.2.trans (by linarith [Real.pi_lt_four])

private lemma late_fine {m : ℕ} (i : Fin n) (j : Fin m) :
    ∃ t ∈ Icc 0 (2 * Real.pi), sample (finProdFinEquiv (i, j)) = late i t := by
  have hn := i.pos
  have hm := j.pos
  refine ⟨2 * Real.pi * j.val / m, ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    gcongr
    exact j.isLt.le
  rw [late, sample, sample, ← Circle.exp_add]
  congr 1
  dsimp [finProdFinEquiv]
  push_cast
  field_simp
  ring

/-- Net property of equally spaced samples. -/
lemma sample_net (hn : 0 < n) (z : Circle) : ∃ i : Fin n, dist (sample i) z ≤ 8/n := by
  let θ := Circle.angleDiff 1 z
  have hθ : 0 ≤ θ := Circle.angleDiff_nonneg ..
  have hθ' : θ < 2 * Real.pi := Circle.angleDiff_lt_two_pi ..
  have hx : θ * n / (2 * Real.pi) < n := by
    rw [div_lt_iff₀ (by positivity), mul_comm (n : ℝ)]
    gcongr
  let i : Fin n := ⟨⌊θ * n / (2 * Real.pi)⌋₊, (Nat.floor_lt (by positivity)).mpr hx⟩
  let t := θ * n - 2 * Real.pi * i.val
  have e : late i t = z := by
    have hz : Circle.exp θ = z := by simpa using Circle.exp_angleDiff_mul (x := 1) (y := z)
    rw [late, sample, ← Circle.exp_add]
    refine (congrArg Circle.exp ?_).trans hz
    dsimp [t]
    field_simp
    ring
  refine ⟨i, e ▸ late_bound i ⟨?_, ?_⟩⟩
  · dsimp [t]
    rw [sub_nonneg, mul_comm (2 * _), ← le_div_iff₀ (by positivity)]
    apply Nat.floor_le (by positivity)
  · have h : θ * n / (2 * Real.pi) < (i.val : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at h
    dsimp [t]
    linarith only [h]

private lemma late_pow (i : Fin n) (t : ℝ) : late i t ^ n = Circle.exp t := by
  have hn := i.pos
  rw [late, mul_pow, sample_pow, one_mul, ← Circle.exp_natCast_mul]
  congr 1
  field_simp

private lemma late_sep (n : ℕ) {a b : ℝ} (h : b - a < 2 * Real.pi) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j : Fin n, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
        dist (late i t) (late j u) < δ → i = j := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases he : i = j
  · exact Eventually.of_forall fun _ _ _ _ _ _ => he
  obtain ⟨ε, hε, heps⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le'
    (f := fun p : ℝ × ℝ => dist (late i p.1) (late j p.2))
    (by unfold late; fun_prop)
    (show ∀ p ∈ Icc a b ×ˢ Icc a b, 0 < dist (late i p.1) (late j p.2) from by
      rintro ⟨t,u⟩ ⟨ht,hu⟩
      apply dist_pos.mpr
      intro e
      have e' := congrArg (· ^ n) e
      dsimp only at e'
      rw [late_pow, late_pow] at e'
      have : t = u := Circle.exp_injOn_Icc h ht hu e'
      subst u
      exact he (sample_injective (mul_right_cancel e)))
  filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ t ht u hu e
  exact False.elim ((heps (t,u) ⟨ht,hu⟩).not_gt (e.trans_le hδ.2))

/-- At any point, at most two coarse arcs interfere, independently of
the fineness of the sample mesh within each arc; with a uniform margin. -/
lemma sample_block_separation (hn : 0 < n) :
    ∃ δ > 0, ∀ z : Circle, ∃ i j : Fin n,
      dist (sample i) z ≤ 10/n ∧ dist (sample j) z ≤ 10/n ∧
      ∀ (k : Fin n) (m : ℕ) (b : Fin m),
        dist (sample (finProdFinEquiv (k,b))) z < δ → k = i ∨ k = j := by
  have hpi := Real.pi_pos
  obtain ⟨δ, h₁, h₂, hδ, hd⟩ := ((late_sep n (a := 0) (b := Real.pi) (by linarith)).and <|
    (late_sep n (a := Real.pi) (b := 2 * Real.pi) (by linarith)).and
      (Ioc_mem_nhdsGT (show 0 < 2 / (n:ℝ) by positivity))).exists
  refine ⟨δ/2, by positivity, fun z => ?_⟩
  have main (I : Set ℝ) (hI : I ⊆ Icc 0 (2 * Real.pi))
      (h : ∀ i j : Fin n, ∀ t ∈ I, ∀ u ∈ I, dist (late i t) (late j u) < δ → i = j) :
      ∃ i : Fin n, dist (sample i) z ≤ 10 / n ∧
        ∀ j : Fin n, ∀ t ∈ I, dist (late j t) z < δ/2 → j = i := by
    by_cases hc : ∃ i : Fin n, ∃ t ∈ I, dist (late i t) z < δ/2
    · obtain ⟨i, t, ht, hd'⟩ := hc
      refine ⟨i, (dist_triangle _ (late i t) _).trans ?_, ?_⟩
      · calc
          _ ≤ 8 / (n:ℝ) + 2 / (n:ℝ) :=
            add_le_add (late_bound i (hI ht)) (hd'.le.trans (by linarith only [hd,hδ]))
          _ = _ := by ring
      · intro j u hu e
        exact h j i u hu t ht ((dist_triangle _ z _).trans_lt (by
          rw [dist_comm z]
          linarith only [e,hd']))
    · obtain ⟨i, hi⟩ := sample_net hn z
      exact ⟨i, hi.trans (by gcongr; norm_num), fun j t ht h => (hc ⟨j,t,ht,h⟩).elim⟩
  obtain ⟨i,hi,hi'⟩ := main _ (Icc_subset_Icc le_rfl (by linarith)) h₁
  obtain ⟨j,hj,hj'⟩ := main _ (Icc_subset_Icc hpi.le le_rfl) h₂
  refine ⟨i,j,hi,hj,?_⟩
  intro k m b h
  obtain ⟨t,ht,e⟩ := late_fine k b
  rw [e] at h
  exact (le_total t Real.pi).imp (fun ht' => hi' k t ⟨ht.1,ht'⟩ h) (fun ht' => hj' k t ⟨ht',ht.2⟩ h)

end OAI.NumberTheory.Transcendence.Schanuel.Window

module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Growth

/-!
# Two-level scores

Bursts multiply the exceptional rows by `exp(S/temp)`, with a scalar
damping on all rows to recenter this operation as a matrix isomorphism.
If the fraction is `ρ`, centering costs `ρ*S`, and centered action costs
`|S|*sqrt(ρ*(1-ρ))` on cold modes.

We use the binary case also to scale the lower block of a shear exactly by
conjugation. This eases corestriction to the MatrixIso signature for shears.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}
variable {M : ThermalReg w}

/-- Two-level diagonal. -/
structure TwoLevel (M : ThermalReg w) where
  S : ℝ
  bad : ∀ i, Finset (M i)
  ρ : ℝ
  limit : Tendsto (fun i => ((bad i).card : ℝ) / M.dim i) w.U (𝓝 ρ)

namespace TwoLevel

variable (b : TwoLevel M)

lemma frac_nonneg : 0 ≤ b.ρ := by
  apply ge_of_tendsto' b.limit
  exact fun i => div_nonneg (Nat.cast_nonneg _) (M.dim_pos i).le

lemma frac_le : b.ρ ≤ 1 := by
  apply le_of_tendsto' b.limit
  exact fun i =>
    (div_le_one (M.dim_pos i)).mpr (Nat.cast_le.mpr (Finset.card_le_univ _))

def score (i : ι) (j : M i) : ℝ :=
  (if j ∈ b.bad i then b.S else 0) - b.S * b.ρ

open scoped BigOperators

lemma moment (f : ℝ → ℝ) :
    Tendsto (fun i => 𝔼 j, f (b.score i j)) w.U
      (𝓝 ((f (b.S - b.S*b.ρ) - f (0 - b.S*b.ρ))*b.ρ + f (0 - b.S*b.ρ))) := by
  let a := f (b.S - b.S*b.ρ)
  let d := f (0 - b.S*b.ρ)
  apply ((b.limit.const_mul (a - d)).add_const d).congr'
  apply Eventually.of_forall; intro i
  have exactEq : (fun j => f (b.score i j)) =
      fun j => (if j ∈ b.bad i then a - d else 0) + d := by
    ext j; unfold score; split
    · exact (sub_add_cancel a d).symm
    · exact (zero_add d).symm
  dsimp only
  rw [exactEq, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ]
  unfold Presentation.Frame.dim
  ring

lemma variance :
    Tendsto (fun i => 𝔼 j, (b.score i j)^2) w.U
      (𝓝 (b.S ^ 2 * b.ρ * (1 - b.ρ))) := by
  have e := b.moment (· ^ 2)
  convert e using 2
  ring

lemma adm : MatrixIso.Admissible w.U.toFilter M.toFrame b.score where
  center := by
    convert b.moment (fun x => x) using 2
    ring
  bdd := ⟨_, b.variance.eventually (ge_mem_nhds (lt_add_one _))⟩

def gate (b : TwoLevel M) : M ⇝ M := MatrixIso.dial M b.adm

lemma gate_mat (i : ι) :
    b.gate.mat i = diagonal (fun j => (Real.exp (b.score i j/w.temp i) : ℂ)) := rfl

lemma gate_back (i : ι) :
    b.gate.back i = diagonal (fun j => (Real.exp (-b.score i j/w.temp i) : ℂ)) := rfl

lemma abs_le (i : ι) (j : M i) : |b.score i j| ≤ |b.S| := by
  have : |b.ρ| ≤ 1 := by simpa [abs_of_nonneg b.frac_nonneg] using b.frac_le
  have h : |1 - b.ρ| ≤ 1 := by
    apply _root_.abs_le.mpr
    exact ⟨by linarith [b.frac_le], by linarith [b.frac_nonneg]⟩
  unfold score
  split
  · rw [← mul_one_sub, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  · rw [zero_sub, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) this

end TwoLevel

lemma bound_diagonal {m : ι → Type*} [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)]
    {d : ∀ i, m i → ℂ} {r : ℝ}
    (h : ∀ᶠ i in w.U, ∀ j, ‖d i j‖ ≤ Real.exp (r/w.temp i)) :
    Bound w (fun i => diagonal (d i)) r := by
  apply bound_exp
  filter_upwards [h] with i hi
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)]
  exact hi

namespace TwoLevel

variable (b : TwoLevel M)

lemma bound_gate : Bound w b.gate.mat |b.S| := by
  apply bound_diagonal
  apply Eventually.of_forall; intro i j
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right (w.temp_pos i)).mpr
    ((le_abs_self _).trans (b.abs_le i j)))

lemma bound_back : Bound w b.gate.back |b.S| := by
  apply bound_diagonal
  apply Eventually.of_forall; intro i j
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right (w.temp_pos i)).mpr
    ((neg_le_abs _).trans (b.abs_le i j)))

end TwoLevel

/-- Half-boost the second binary letter, damping the first by the same amount. -/
def binaryScale (w : ThermalScale ι) (r : ℝ) : TwoLevel (ThermalReg.const w (Fin 2)) where
  S := r
  bad _ := {1}
  ρ := 1/2
  limit := by
    change Tendsto (fun _ => (({1} : Finset (Fin 2)).card : ℝ) / Fintype.card (Fin 2)) _ _
    simp

lemma binaryScale_score (w : ThermalScale ι) (r : ℝ) (i : ι) :
    (binaryScale w r).score i = ![-(r/2), r/2] := by
  ext j; change Fin 2 at j; fin_cases j <;> simp [binaryScale, TwoLevel.score] <;> ring

/-- Factor a bounded diagonal through a contraction, scalar gain
and two-level centered burst. On large indices only. -/
lemma TwoLevel.factor (b : TwoLevel M) (d : ∀ i, M i → ℂ)
    (h : ∀ᶠ i in w.U, ∀ j,
      ‖d i j‖ ≤ Real.exp ((if j ∈ b.bad i then b.S else 0) / w.temp i)) :
    ∃ c : ∀ i, M i → ℂ,
      (∀ i j, ‖c i j‖ ≤ 1) ∧
      ∀ᶠ i in w.U, diagonal (d i) =
        scale w (b.S*b.ρ) (fun i => diagonal (c i) * b.gate.mat i) i := by
  classical
  let vol (i : ι) (j : M i) : ℝ := if j ∈ b.bad i then b.S else 0
  let x (i : ι) (j : M i) : ℝ := Real.exp (vol i j / w.temp i)
  have pos (i : ι) (j : M i) : 0 < x i j := Real.exp_pos _
  let c (i : ι) (j : M i) := if ‖d i j‖ ≤ x i j then d i j / x i j else 0
  refine ⟨c, ?_, ?_⟩
  · intro i j
    unfold c; split
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (pos i j).le]
      exact (div_le_one (pos i j)).mpr ‹_›
    · simp
  filter_upwards [h] with i hi
  rw [scale, TwoLevel.gate_mat, diagonal_mul_diagonal]
  ext j k
  by_cases hj : j = k
  · subst k
    rw [diagonal_apply_eq, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, mul_left_comm,
      ← Complex.ofReal_mul, ← Real.exp_add, ← add_div, TwoLevel.score, add_sub_cancel]
    change _ = c i j * (x i j)
    rw [show c i j = d i j / x i j from ite_eq_left (hi j)]
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pos i j).ne')]
  · rw [diagonal_apply_ne _ hj, Matrix.smul_apply, diagonal_apply_ne _ hj, smul_zero]

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

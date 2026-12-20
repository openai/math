module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Ideals
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Poisson

/-! Hartley lattice for a generalized divisor (nonzero fractional ideal plus Archimedean data). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real NumberField Module
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

def offset : ℝ := finrank ℚ K * rdLog K / 2

abbrev Y := InfinitePlace K → ℝ

variable {K}

def sumArch (y : Y K) : ℝ := ∑ w, (w.mult : ℝ) * y w

/-- Log covolume. -/
def deg (J : FI K) (y : Y K) := offset K + mass J + sumArch y

lemma sumArch_eq (y : Y K) :
    sumArch y = ∑ σ : Arch K, y (.mk σ) := by
  classical
  unfold sumArch
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun σ ↦ y (.mk σ))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ y w)
    (fun _ h ↦ congrArg y (Finset.mem_filter.mp h).2), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

lemma det_basis (J : FI K) [DecidableEq (Arch K)] :
    |(Matrix.of (fun σ i ↦ hart σ ((latBasis J) i).val)).det| =
      exp (offset K + mass J) := by
  let b := (RingOfIntegers.basis K).reindex (HR.archIdx (integralBasis K))
  let b' := b.localizationLocalization ℚ ℤ⁰ K
  let a (i) := ((latBasis J) i).val
  have hd : Algebra.discr ℚ a =
      (FractionalIdeal.absNorm J.val)^2 * Algebra.discr ℚ b' := by
    have h := Algebra.discr_of_matrix_vecMul b' (b'.toMatrix a)
    rw [Basis.toMatrix_map_vecMul, ← Basis.det_apply] at h
    have hn : |b'.det a| = _ :=
      FractionalIdeal.abs_det_basis_change b J.val (latBasis J)
    rwa [← hn, sq_abs]
  apply (sq_eq_sq₀ (abs_nonneg _) (exp_pos _).le).mp
  rw [HR.hart_det a, hd]
  unfold b'
  rw [Algebra.discr_localizationLocalization, discr_eq_discr, Rat.cast_mul, Rat.cast_pow,
    abs_mul, abs_of_nonneg (sq_nonneg _), exp_add, mul_pow, mass, exp_log (absNorm_pos J),
    offset, pow_two (exp _), ← exp_add, add_halves, exp_rdLog, mul_comm]
  simp

def lat (J : FI K) (y : Y K) : Node J →+ (Arch K → ℝ) where
  toFun x σ := exp (y (.mk σ)) * hart σ x.val
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

omit [NumberField K] in
lemma lat_apply (J : FI K) (y : Y K) (x) (σ) :
    lat J y x σ = exp (y (.mk σ)) * hart σ x.val := rfl

lemma lat_tile (J : FI K) (y : Y K) : Nonempty (HR.Tiling (lat J y) (deg J y)) := by
  classical
  let e (σ : Arch K) := (Pi.evalAddMonoidHom (fun _ : Arch K ↦ ℝ) σ).comp (lat J y)
  have h : |(Matrix.of fun σ i ↦ e σ (latBasis J i)).det| = exp (deg J y) := by
    change |(Matrix.of fun σ i ↦ exp (y (.mk σ)) * hart σ (latBasis J i).val).det| = _
    have d := Matrix.det_mul_column (fun σ ↦ exp (y (.mk σ)))
        (Matrix.of fun σ i ↦ hart σ (latBasis J i).val)
    simp only [Matrix.of_apply] at d
    rw [d, ← exp_sum, abs_mul, abs_of_pos (exp_pos _), det_basis,
      ← sumArch_eq, mul_comm, ← exp_add]
    rfl
  exact ⟨(HR.tiling_basis e (latBasis J) (deg J y) h).choose⟩

lemma deg_dual (J : FI K) (y : Y K) :
    deg (dual J) (-y) = -deg J y := by
  simp only [deg, mass_dual, offset, sumArch, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

omit [NumberField K] in
lemma arch_mk_star (σ : Arch K) : InfinitePlace.mk (star σ) = InfinitePlace.mk σ :=
  InfinitePlace.mk_conjugate_eq σ

lemma qf_lat (J : FI K) (y : Y K) (x) :
    qf (lat J y x) = sumArch (fun w ↦ (exp (y w) * w x.val)^2) := by
  rw [sumArch_eq]
  simp_rw [qf, lat_apply, mul_pow]
  exact sum_weight_hart_sq x.val (fun σ ↦ exp (y (.mk σ)) ^ 2)
    (fun σ ↦ by rw [arch_mk_star])

lemma lat_inj (J : FI K) (y : Y K) : Function.Injective (lat J y) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  by_contra hn
  have hv : x.val ≠ 0 := fun h ↦ hn (Subtype.ext h)
  have : 0 < qf (lat J y x) := by
    rw [qf_lat, sumArch_eq]
    exact Finset.sum_pos (fun σ _ ↦ pow_pos
      (mul_pos (exp_pos _) ((InfinitePlace.mk σ).val.pos hv)) _) Finset.univ_nonempty
  simp [hx, qf] at this

lemma pairing (J : FI K) (y : Y K) (i : Node (dual J)) (g : Node J) :
    ∃ n : ℤ, (fun σ ↦ lat (dual J) (-y) i (star σ)) ⬝ᵥ lat J y g = n := by
  obtain ⟨n, hn⟩ :=
    (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) J.ne_zero).mp i.property _ g.property
  rw [Algebra.traceForm_apply, mul_comm] at hn
  refine ⟨n, ?_⟩
  refine Eq.trans ?_ ((hart_pairing g.val i.val).trans (by rw [← hn]; simp))
  unfold dotProduct
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  beta_reduce
  rw [lat_apply, lat_apply, Pi.neg_apply, arch_mk_star, exp_neg]
  field_simp

lemma gau_star (f : Arch K → ℝ) :
    gau 1 (fun σ ↦ f (star σ)) = gau 1 f := by
  have q : qf (fun σ ↦ f (star σ)) = qf f :=
    Equiv.sum_comp (star_involutive.toPerm (star : Arch K → _)) (fun σ ↦ (f σ)^2)
  rw [gau, q]; rfl

lemma theta_dual_le (J : FI K) (y : Y K) :
    theta (lat (dual J) (-y)) ≤ exp (deg J y) * theta (lat J y) := by
  have := countable_field K
  obtain ⟨T⟩ := lat_tile J y
  have hinj : Function.Injective (fun i σ ↦ lat (dual J) (-y) i (star σ)) := by
    intro a b h
    apply lat_inj (dual J) (-y)
    funext σ
    simpa using congrFun h (star σ)
  simpa only [gau_star, theta] using poisson_ge T _ hinj (pairing J y)

lemma theta_eq (J : FI K) (y : Y K) :
    theta (lat J y) = exp (-deg J y) * theta (lat (dual J) (-y)) := by
  have h := theta_dual_le (dual J) (-y)
  rw [dual_dual, neg_neg, deg_dual] at h
  refine le_antisymm h ?_
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact theta_dual_le J y

lemma theta_conv (J : FI K) (y : Y K) :
    Summable (fun x ↦ gau 1 (lat J y x)) := by
  have := countable_field K
  exact summable_theta (lat_tile J y).some

end OAI.NumberTheory.RankCircuits.Zeta

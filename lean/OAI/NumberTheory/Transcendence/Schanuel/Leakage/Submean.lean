module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Shear
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.AnalyticData

/-!
# Leakage submean, contraction and burst estimate
-/

public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace Derive

open CAT OAI.Analysis.BlockShear

variable {E : ThermalSystem w} {A B : ThermalReg w}

open MeasureTheory Metric

variable (P : RowMaps E.cold)

private lemma analytic_lower {m : Type*} [Fintype m] [DecidableEq m]
    {f : ℂ → Matrix m m ℂ} {s : Set ℂ} (hf : AnalyticOnNhd ℂ f s) :
    AnalyticOnNhd ℂ (fun z => lower (f z)) s := by
  refine analyticOnNhd_l2.mpr ?_
  rintro ⟨j, a⟩ ⟨k, b⟩
  simp only [lower_single, Matrix.add_apply, kroneckerMap_apply]
  exact analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_l2.mp hf a b))

lemma major [HasHol E] {A : ThermalReg w}
    (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (hm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => f i (z i)))
    (x y : C(Circle, E A)) (c : C(Circle, ℝ))
    (h : ∀ (z : ι → Circle) (p : Circle), Tendsto z w.U (𝓝 p) →
      P.leak (x p) (y p) (fun i => f i (z i)) ≤ c p) :
    P.leak (wCenter x) (wCenter y) (fun i => f i 0) ≤ ∫ z, c z ∂circleMeasure := by
  let l : C(Circle, E (double w ◇ A)) :=
    ⟨fun p => P.paste (x p) (y p),
      P.wMap_paste.continuous.comp (x.continuous.prodMk y.continuous)⟩
  rw [RowMaps.leak, P.wMap_paste.map x y l (fun _ => rfl), dist_comm]
  refine HasHol.major (fun i z => lower (f i z)) ?_
    (fun z => shear A (fun i => f i (z i))) ?_ l l c ?_
  · filter_upwards [hf] with i hi
    exact ⟨(analytic_lower hi).continuousOn, (analytic_lower hi).mono ball_subset_closedBall⟩
  · exact fun z hz => .of_forall (matrix A (hm z hz))
  · intro z p hz
    rw [dist_comm]
    exact h z p hz

lemma maximum [HasHol E] {A : ThermalReg w}
    (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (hm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => f i (z i)))
    (x y : E A) {C : ℝ}
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = 1) →
      P.leak x y (fun i => f i (z i)) ≤ C)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    P.leak x y (fun i => f i (z i)) ≤ C := by
  have ha : ∀ᶠ i in w.U,
      AnalyticOnNhd ℂ (fun t => f i (sandwich (z i) t)) (closedBall 0 1) := by
    filter_upwards [hf] with i hi
    refine hi.comp (sandwich_analytic (z i)) ?_
    intro t ht
    rw [mem_closedBall_zero_iff] at ht ⊢
    exact sandwich_le (hz i) ht
  have hi := major P _ ha
    (fun t ht => hm (fun i => sandwich (z i) (t i)) (fun i => sandwich_le (hz i) (ht i)))
    (.const _ x) (.const _ y) (.const _ C)
    (fun t _ _ => h _ (fun i => sandwich_norm (hz i) (Circle.norm_coe _)))
  simpa only [wCenter_const, sandwich_zero, ContinuousMap.const_apply, integral_const,
    probReal_univ, one_smul] using hi

/-! ## Mode effects -/

-- Here we take the postcomposition law as input; established separately.
@[expose] def PostLaw : Prop :=
  ∀ {A : ThermalReg w} (t : A ⇝ A) (x y : E A)
    (_ : Moderate w t.mat) {f : PostMat A} (_ : Moderate w f),
    P.leak x (run t y) (fun i => t.mat i * f i) = P.leak x y f

variable (law : PostLaw P) {M : ThermalReg w}

private lemma mod_act (g : M ⇝ M) (hg : Moderate w g.mat) :
    Moderate w ((g ⨷ idG) : M ◇ A ⇝ M ◇ A).mat := by
  refine (hg.kronecker (moderate_one w (N := A))).congr (.of_forall fun i => ?_)
  rw [MatrixIso.mat_par, MatrixIso.mat_idG]

include law in
private lemma post_mode (g : M ⇝ M) (hg : Moderate w g.mat)
    (x : E (M ◇ A)) (y : E A)
    {f : PostMat (M ◇ A)} (hf : Moderate w f) :
    P.leak x (run g (E.cold M) ⊠ y)
      (fun i => (g.mat i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) =
      P.leak x (E.cold M ⊠ y) f := by
  have h := law _ x (E.cold M ⊠ y) (mod_act g hg) hf
  rw [run_par, run_id] at h
  simpa only [MatrixIso.mat_par, MatrixIso.mat_idG] using h

private lemma findUnitary (u : PostMat M)
    (hu : ∀ᶠ i in w.U, (u i)ᴴ * u i = 1) :
    ∃ g : M ⇝ M, Bound w g.mat 0 ∧ Bound w g.back 0 ∧
      ∀ᶠ i in w.U, u i = g.mat i := by
  classical
  let v : PostMat M := fun i => if (u i)ᴴ * u i = 1 then u i else 1
  have inv (i : ι) : star (v i) * v i = 1 := by
    unfold v
    split
    · exact ‹_›
    · simp
  have hv : Bound w v 0 := by
    refine bound_of_const 1 (.of_forall fun i => ?_)
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq, ← CStarRing.norm_star_mul_self, inv, one_pow]
    exact le_of_eq (norm_one)
  have hb : Bound w (fun i => star (v i)) 0 :=
    hv.of_norm_le (.of_forall fun i => (norm_star _).le)
  let g : M ⇝ M :=
    { mat := v
      back := fun i => star (v i)
      ok := .tight (fun i => mul_eq_one_comm.mpr (inv i)) inv hv hb }
  exact ⟨g, hv, hb, hu.mono fun i hi => (ite_eq_left hi).symm⟩

include law in
lemma unitary [TightFix E] {M A : ThermalReg w}
    (x : E (M ◇ A)) (y : E A) (u : PostMat M)
    (hu : ∀ᶠ i in w.U, (u i)ᴴ * u i = 1) {f : PostMat (M ◇ A)} (hf : Moderate w f) :
    P.leak x (E.cold M ⊠ y)
      (fun i => (u i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) =
    P.leak x (E.cold M ⊠ y) f := by
  obtain ⟨g, hg, hb, hu⟩ := findUnitary u hu
  have hp := post_mode P law g hg.moderate x y hf
  rw [TightFix.run_tight g hg hb] at hp
  refine Eq.trans (congr P x _ ?_) hp
  filter_upwards [hu] with i hi
  rw [hi]

private lemma diag_unitary {m : Type} [DecidableEq m] [Fintype m]
    (d : m → ℂ) (h : ∀ j, ‖d j‖ = 1) :
    (diagonal d)ᴴ * diagonal d = 1 := by
  ext j k
  rw [mul_diagonal, conjTranspose_apply]
  by_cases e : j = k
  · subst k; simp [Complex.conj_mul', h]
  · simp [one_apply, e, Ne.symm e]

private lemma analytic_door {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (d : m → ℂ) (f : Matrix (m × n) (m × n) ℂ) :
    AnalyticOnNhd ℂ (fun z =>
      (diagonal (fun j => sandwich (d j) z) ⊗ₖ (1 : Matrix n n ℂ)) * f)
      (closedBall 0 1) := by
  refine AnalyticOnNhd.mul ?_ analyticOnNhd_const
  refine analyticOnNhd_l2.mpr ?_
  rintro ⟨j, a⟩ ⟨k, b⟩
  simp only [kroneckerMap_apply]
  refine AnalyticOnNhd.mul ?_ analyticOnNhd_const
  by_cases e : j = k
  · subst k; simp only [diagonal_apply_eq]; exact sandwich_analytic _
  · simp only [diagonal_apply_ne _ e]
    exact analyticOnNhd_const

include law in
lemma contract [HasHol E] [TightFix E]
    (x : E (M ◇ A)) (y : E A)
    {f : PostMat (M ◇ A)} (hf : Moderate w f)
    (d : ∀ i, M i → ℂ) (hd : ∀ i j, ‖d i j‖ ≤ 1) :
    P.leak x (E.cold M ⊠ y)
      (fun i => (diagonal (d i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) ≤
    P.leak x (E.cold M ⊠ y) f := by
  let u (i : ι) (z : ℂ) := diagonal (fun j => sandwich (d i j) z)
  let F (i : ι) (z : ℂ) := (u i z ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i
  have he : ∀ i, F i 0 = (diagonal (d i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i := by
    simp only [F, u, sandwich_zero, implies_true]
  simp only [← he]
  refine maximum P (A := M ◇ A) F (.of_forall fun i => ?_) ?_ x _ ?_ (fun _ => 0) (by simp)
  · exact analytic_door (d i) (f i)
  · intro z hz
    have hu : Bound w (fun i => u i (z i)) 0 := by
      refine bound_diagonal (.of_forall fun i j => ?_)
      rw [zero_div, Real.exp_zero]
      exact sandwich_le (hd i j) (hz i)
    exact (hu.moderate.kronecker (moderate_one w (N := A))).mmul hf
  · intro z hz
    refine (unitary P law x y (fun i => u i (z i)) ?_ hf).le
    exact .of_forall fun i => diag_unitary _ fun j => sandwich_norm (hd i j) (hz i)

include P in
lemma burst_cost (b : TwoLevel M) (hs : 0 ≤ b.S) (y : E A) :
    dist (E.cold M ⊠ y) (run b.gate (E.cold M) ⊠ y) ≤ b.S * Real.sqrt b.ρ := by
  let p (i : ι) (j : M i) := decide (j ∈ b.bad i)
  let s (c : Bool) := (if c then b.S else 0) - b.S * b.ρ
  have he : (fun i j => s (p i j)) = b.score := by
    ext i j
    simp [s, p, TwoLevel.score]
  have hm := P.dist_dial_paint_sq p s b.gate (by rw [he]; exact .of_forall fun _ => rfl)
    (fun _ => y)
  rw [P.paint_const, run_par, run_id] at hm
  have hv := b.variance
  rw [← he] at hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [tendsto_nhds_unique hm hv, mul_pow, Real.sq_sqrt b.frac_nonneg]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) b.frac_nonneg)
    (sub_le_self _ b.frac_nonneg)

include law in
lemma burst (b : TwoLevel M) (hs : 0 ≤ b.S)
    (x : E (M ◇ A)) (y : E A)
    {f : PostMat (M ◇ A)} (hf : Moderate w f) :
    P.leak x (E.cold M ⊠ y)
      (fun i => (b.gate.mat i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) ≤
    P.leak x (E.cold M ⊠ y) f + 2 * (b.S * Real.sqrt b.ρ) := by
  apply (lip P x _ x (run b.gate (E.cold M) ⊠ y) _).trans
  rw [post_mode P law _ b.bound_gate.moderate x y hf,
    dist_self, max_eq_right dist_nonneg]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (burst_cost P b hs y) (by norm_num))

include law in
lemma diag [TightFix E] [HasHol E] {M A : ThermalReg w}
    (x : E (M ◇ A)) (y : E A)
    {f : PostMat (M ◇ A)} (hf : Moderate w f)
    (S : ℝ) (bad : ∀ i, Finset (M i)) (ρ : ℝ)
    (hs : 0 ≤ S) (hp : Tendsto (fun i => ((bad i).card : ℝ) / M.dim i) w.U (𝓝 ρ))
    (d : ∀ i, M i → ℂ)
    (hd : ∀ᶠ i in w.U, ∀ j, ‖d i j‖ ≤ Real.exp ((if j ∈ bad i then S else 0) / w.temp i)) :
    P.leak x (E.cold M ⊠ y)
      (fun i => (diagonal (d i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) ≤
    P.leak x (E.cold M ⊠ y) f + 4 * S * Real.sqrt ρ := by
  let b : TwoLevel M := ⟨S, bad, ρ, hp⟩
  obtain ⟨c, hc, h⟩ := b.factor d hd
  let g := scale w (S*ρ) f
  let G : PostMat (M ◇ A) := fun i =>
    (b.gate.mat i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * g i
  have hg : Moderate w g := hf.scale _
  have hG : Moderate w G :=
    (b.bound_gate.moderate.kronecker (moderate_one w (N := A))).mmul hg
  have hρ : 0 ≤ ρ := b.frac_nonneg
  calc
    _ = P.leak x (E.cold M ⊠ y) (fun i =>
          (diagonal (c i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * G i) := by
      apply congr
      filter_upwards [h] with i hi
      dsimp only [G, g]
      rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hi,
        scale, scale, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul]
    _ ≤ P.leak x (E.cold M ⊠ y) G := contract P law x y hG c hc
    _ ≤ P.leak x (E.cold M ⊠ y) g + 2 * (S * Real.sqrt ρ) := burst P law b hs x y hg
    _ ≤ (P.leak x (E.cold M ⊠ y) f + |S*ρ|) + 2 * (S * Real.sqrt ρ) :=
      add_le_add (scale_leak P x _ hf _) le_rfl
    _ ≤ _ := by
      have hp : ρ ≤ Real.sqrt ρ :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hρ b.frac_le)
      rw [abs_of_nonneg (mul_nonneg hs hρ)]
      linarith [mul_nonneg hs (Real.sqrt_nonneg ρ), mul_le_mul_of_nonneg_left hp hs]

end Derive

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

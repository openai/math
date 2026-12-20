module

public import OAI.NumberTheory.RankCircuits.Analytic.Hartley
public import OAI.NumberTheory.RankCircuits.Analytic.Tiling

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR

open NumberField Module Real

variable {K : Type*} [Field K] [NumberField K]

/-- Determinant formula via the trace pairing. -/
lemma hart_det [DecidableEq (Arch K)] (b : Arch K → K) :
    |(Matrix.of fun σ i ↦ hart σ (b i)).det| ^ 2 = |(Algebra.discr ℚ b : ℝ)| := by
  let A := Matrix.of fun σ i ↦ hart σ (b i)
  let P : Equiv.Perm (Arch K) := star_involutive.toPerm _
  rw [Algebra.discr_def]
  change |A.det| ^ 2 = |(algebraMap ℚ ℝ) _|
  rw [RingHom.map_det]
  have heq : (algebraMap ℚ ℝ).mapMatrix (Algebra.traceMatrix ℚ b) =
      A.transpose * A.submatrix P id := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Matrix.map_apply, Matrix.mul_apply]
    exact (hart_pairing ..).symm
  rw [heq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_permute, abs_mul, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign P) with h | h <;> rw [h] <;> simp [sq]

/-- Reindex a rational basis by embeddings. -/
def archIdx {ι : Type*} [Fintype ι] (b : Basis ι ℚ K) : ι ≃ Arch K :=
  Fintype.equivOfCardEq (((finrank_eq_card_basis b).symm.trans (Embeddings.card K ℂ).symm))

private lemma integerTiles_basis (b : Basis (Arch K) ℤ (𝓞 K)) :
    ∃ T : Tiling (fun g (σ : Arch K) ↦ har σ g) (finrank ℚ K * rdLog K / 2),
      T.rad = 1 + ∑ i, ‖fun σ ↦ har σ (b i)‖ := by
  classical
  apply tiling_basis har b
  apply (sq_eq_sq₀ (abs_nonneg _) (exp_pos _).le).mp
  have h (i) : b.localizationLocalization ℚ (nonZeroDivisors ℤ) K i = (b i : K) := by
    rw [Basis.localizationLocalization_apply]
  simp only [har_def, ← h]
  rw [hart_det, Algebra.discr_localizationLocalization, discr_eq_discr,
    sq, ← exp_add, add_halves, exp_rdLog]
  simp

lemma integerTiles_exists :
    ∃ T : Tiling (fun g (σ : Arch K) ↦ har σ g) (finrank ℚ K * rdLog K / 2),
      ∀ R : Tiling (fun g (σ : Arch K) ↦ har σ g) (finrank ℚ K * rdLog K / 2),
         T.rad ≤ R.rad + 1 := by
  let e := archIdx (integralBasis K)
  obtain ⟨T, -⟩ := integerTiles_basis ((RingOfIntegers.basis K).reindex e)
  obtain ⟨_, ⟨U, rfl⟩, h⟩ := exists_lt_of_csInf_lt
    ⟨_, Set.mem_range_self (f := Tiling.rad) T⟩ (lt_add_one _)
  refine ⟨U, fun R ↦ h.le.trans (add_le_add (csInf_le ⟨1, ?_⟩ (Set.mem_range_self R)) le_rfl)⟩
  rintro _ ⟨X, rfl⟩
  exact X.one_le_rad

variable (K)

/-- Chosen tiling. -/
def tiles := (integerTiles_exists (K := K)).choose

/-- Tile radius. -/
def rad : ℝ := (tiles K).rad

lemma one_le_rad : 1 ≤ rad K := (tiles K).one_le_rad
lemma rad_pos : 0 < rad K := zero_lt_one.trans_le (one_le_rad K)

variable {K}

lemma rad_bound {I : Type*} (b : Basis I ℤ (𝓞 K)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i (σ : Arch K), ‖σ (b i)‖ ≤ exp B) :
    rad K ≤ 10 * finrank ℚ K * exp B := by
  let e := (b.indexEquiv (RingOfIntegers.basis K)).trans (archIdx (integralBasis K))
  obtain ⟨T, h⟩ := integerTiles_basis (b.reindex e)
  refine ((integerTiles_exists (K := K)).choose_spec T).trans ?_
  rw [h]
  have h1 (i) : ‖fun σ ↦ har σ ((b.reindex e) i)‖ ≤ 2 * exp B := by
    rw [pi_norm_le_iff_of_nonneg (by positivity), Basis.reindex_apply]
    intro σ
    exact (abs_har_le ..).trans (mul_le_mul_of_nonneg_left (hb _ σ) (by norm_num))
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h1 i)
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul] at h2
  have h3 : 1 ≤ (finrank ℚ K : ℝ) := by exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  nlinarith [one_le_exp_iff.mpr hB]

lemma exists_har_close (c : Arch K → ℝ) :
    ∃ x : 𝓞 K, ∀ σ, |har σ x - c σ| ≤ rad K := by
  obtain ⟨x, h, -⟩ := (tiles K).partitions c
  refine ⟨x, fun σ ↦ ?_⟩
  rw [abs_sub_comm]
  exact (norm_le_pi_norm (c - fun τ ↦ har τ x) σ).trans ((tiles K).norm_le_rad _ h)

/-- Approximate arbitrary real coordinates. -/
def approx (c : Arch K → ℝ) : 𝓞 K := (exists_har_close c).choose

lemma approx_close (c : Arch K → ℝ) (σ) :
    |har σ (approx c) - c σ| ≤ rad K := (exists_har_close c).choose_spec σ

theorem box_finite (c s : Arch K → ℝ) :
    Set.Finite {x : 𝓞 K | ∀ σ, |har σ x - c σ| ≤ s σ / 2} := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun σ ↦ s σ / 2 + |c σ|)).bddAbove
  have hi : Function.Injective (fun x : 𝓞 K ↦ (x : K)) := Subtype.val_injective
  apply ((Embeddings.finite_of_norm_le K ℂ b).preimage hi.injOn).subset
  intro x hx
  have bd (σ) : |har σ x| ≤ b := by
    refine le_trans ?_ (hb (Set.mem_range_self σ))
    rw [← sub_add_cancel (har σ x) (c σ)]
    exact (abs_add_le ..).trans (add_le_add (hx σ) le_rfl)
  exact ⟨x.2, fun _ ↦ norm_le_har (bd _) (bd _)⟩

/-- Integer points in a closed box with center and sides. -/
def box (c s : Arch K → ℝ) : Finset (𝓞 K) := (box_finite c s).toFinset

lemma mem_box {c s : Arch K → ℝ} {x : 𝓞 K} :
    x ∈ box c s ↔ ∀ σ, |har σ x - c σ| ≤ s σ / 2 :=
  Set.Finite.mem_toFinset ..

/-- Constant side box. -/
def ball (c : Arch K → ℝ) (s : ℝ) := box c (fun _ ↦ s)

lemma mem_ball {c : Arch K → ℝ} {s : ℝ} {x : 𝓞 K} :
    x ∈ ball c s ↔ ∀ σ, |har σ x - c σ| ≤ s / 2 := mem_box

open MeasureTheory

private def rect (c w : Arch K → ℝ) : Set (Arch K → ℝ) :=
  Set.univ.pi (fun σ ↦ Set.Icc (c σ - exp (w σ) / 2) (c σ + exp (w σ) / 2))

private lemma vol_rect (c w : Arch K → ℝ) :
    volume (rect c w) = ENNReal.ofReal (exp (∑ σ, w σ)) := by
  rw [rect, volume_pi, Measure.pi_pi, exp_sum,
    ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [volume_Icc]
  congr 1
  ring

lemma box_upper (c s w : Arch K → ℝ) (hne : (box c s).Nonempty)
    (h : ∀ σ, s σ + 2 * rad K ≤ exp (w σ)) :
    log (box c s).card ≤ (∑ σ, w σ) - finrank ℚ K * rdLog K / 2 := by
  rw [le_sub_iff_add_le]
  refine (tiles K).log_upper _ hne _ ?_ _ (vol_rect c w).le
  intro g hg x hx σ _
  have h' : |x σ - har σ g| ≤ rad K :=
    (norm_le_pi_norm (x - fun τ ↦ har τ g) σ).trans hx
  constructor <;> linarith [abs_le.mp h', abs_le.mp (mem_box.mp hg σ), h σ]

lemma box_lower (c s w : Arch K → ℝ)
    (h : ∀ σ, exp (w σ) + 2 * rad K ≤ s σ) :
    (box c s).Nonempty ∧
      (∑ σ, w σ) - finrank ℚ K * rdLog K / 2 ≤ log (box c s).card := by
  rw [sub_le_iff_le_add]
  refine (tiles K).log_lower _ _ ?_ _ (vol_rect c w).ge
  intro x hx g hg
  rw [mem_box]
  intro σ
  have h' : |x σ - har σ g| ≤ rad K :=
    (norm_le_pi_norm (x - fun τ ↦ har τ g) σ).trans hg
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h', (hx σ trivial).1, (hx σ trivial).2, h σ]

/-- Log cardinality of large boxes. -/
lemma box_exp (c w : Arch K → ℝ) (h : ∀ σ, 4 * rad K ≤ exp (w σ)) :
    (box c (fun σ ↦ exp (w σ))).Nonempty ∧
      |log (box c (fun σ ↦ exp (w σ))).card - ((∑ σ, w σ) - finrank ℚ K * rdLog K / 2)| ≤
      ∑ σ, 4 * rad K / exp (w σ) := by
  obtain ⟨hne, lo⟩ := box_lower c (fun σ ↦ exp (w σ))
    (fun σ ↦ w σ - 4 * rad K / exp (w σ)) (by
      intro σ
      rw [← le_sub_iff_add_le, exp_sub, div_le_iff₀ (exp_pos _)]
      have : 0 ≤ exp (w σ) - 2*rad K := by linarith [h σ, rad_pos K]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) this)
      field_simp
      nlinarith [rad_pos K, h σ])
  have hi := box_upper c (fun σ ↦ exp (w σ))
    (fun σ ↦ w σ + 4 * rad K / exp (w σ)) hne (by
      intro σ
      rw [exp_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le)
      rw [mul_add, mul_div_cancel₀ _ (exp_pos _).ne']
      linarith [rad_pos K])
  rw [Finset.sum_add_distrib] at hi
  rw [Finset.sum_sub_distrib] at lo
  exact ⟨hne, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma ball_exp (c : Arch K → ℝ) (w : ℝ) (h : 4 * rad K ≤ exp w) :
    (ball c (exp w)).Nonempty ∧
      |log (ball c (exp w)).card - finrank ℚ K * (w - rdLog K / 2)| ≤
      finrank ℚ K * (4 * rad K / exp w) := by
  rw [mul_sub, ← mul_div_assoc]
  simpa [Embeddings.card, ball] using box_exp c (fun _ ↦ w) (fun _ ↦ h)

end OAI.NumberTheory.RankCircuits.HR

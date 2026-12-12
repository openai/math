module

public import OAI.NumberTheory.Transcendence.Arith.Gauge.Exact
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Core
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Nonarchimedean local determinant arguments

* Determinant comparison by triangular lifts.
* Codimension bound.
* Behavior under scalar extension, in particular extension with
  block concatenation on a Gauss field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Module Real Function

/-- A single ultrametric place. -/
structure Local (K : Type*) [Field K] where
  abs : AbsoluteValue K ℝ
  nonarch : IsNonarchimedean abs

instance {K : Type*} [Field K] : System (Local K) K where
  abv := Local.abs
  IsArch _ := False
  nonarch v _ := v.nonarch
  mean _ := 0
  light _ := True

section Normed

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]

def spot : Local K :=
  ⟨Gauss.pullAbs (.id K), IsUltrametricDist.norm_add_le_max⟩

@[simp] theorem spot_apply (a : K) : abv (spot K) a = ‖a‖ := rfl

theorem spot_fin : ¬ IsArch (spot K) := id

variable {K} {V : Type*} [AddCommGroup V] [Module K V]

theorem IsSeminorm.isGauge [CompleteSpace K] [FiniteDimensional K V]
    {g : V → ℝ} (hg : IsSeminorm (spot K) g) (sep : ∀ x, g x = 0 → x = 0) :
    IsGauge (spot K) g := by
  let : Norm V := ⟨g⟩
  have core : NormedSpace.Core K V :=
    ⟨⟨hg.nonneg,hg.smul,hg.add_le⟩,fun x ↦ ⟨sep x, by rintro rfl; exact hg.map_zero⟩⟩
  let := NormedAddCommGroup.ofCore core
  let := NormedSpace.ofCore core
  exact ⟨hg, fun f ↦ ⟨_,(LinearMap.toContinuousLinearMap f).le_opNorm⟩⟩

theorem IsSeminorm.continuous_combo
    {g : V → ℝ} (hg : IsSeminorm (spot K) g) {ι : Type*} [Fintype ι] (v : ι → V) :
    Continuous (fun x : ι → K ↦ g (∑ i, x i • v i)) := by
  let : Norm V := ⟨g⟩
  let := SeminormedAddCommGroup.ofCore (show SeminormedSpace.Core K V from
    ⟨hg.nonneg,hg.smul,hg.add_le⟩)
  let : NormedSpace K V := { norm_smul_le := fun a x ↦ (hg.smul a x).le }
  show Continuous (fun x : ι → K ↦ ‖∑ i, x i • v i‖)
  fun_prop

end Normed

section

variable {P K : Type*} [Field K] [System P K]
    {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : P} {g h : V → ℝ}

theorem logDet_diff_basis (hg : IsGauge v g) (hh : IsGauge v h)
    (b : Basis ι K V) (c : Basis κ K V) :
    logDet v g b - logDet v h b = logDet v g c - logDet v h c := by
  let e : ι ≃ κ := b.indexEquiv c
  rw [← logDet_reindex _ _ e b, ← logDet_reindex _ _ e b,
    hg.logDet_change c, hh.logDet_change c, add_sub_add_right_eq_sub]

/-- Determinant gap on a subspace: at most ambient gap plus codimension times
a crude reverse gap. -/
theorem logDet_diff_sub (hv : ¬ IsArch v)
    (hg : IsGauge v g) (hh : IsGauge v h)
    {i : U →ₗ[K] V} (hi : Injective i)
    (b : Basis ι K U) (c : Basis κ K V)
    (r : ℝ) (rev : ∀ x, h x ≤ exp r * g x) :
    logDet v (fun x ↦ g (i x)) b - logDet v (fun x ↦ h (i x)) b ≤
      logDet v g c - logDet v h c + ((finrank K V : ℝ) - finrank K U) * r := by
  have := Module.Finite.of_basis c
  let π := i.range.mkQ
  have hπ : Surjective π := Submodule.mkQ_surjective _
  let q := finBasis K (V ⧸ i.range)
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hπ
    (show Exact i π from fun x ↦ Submodule.Quotient.mk_eq_zero _) b q
  have h₁ := hg.le_logDet_exact hd hi hπ
  rw [arch_eq_zero hv, mul_zero, add_zero] at h₁
  have h₂ := hh.logDet_exact_le hd hπ
  have hq (x) : quotient h π x ≤ exp r * quotient g π x :=
    le_mul_quotient hπ (exp_pos _).le (by
      rintro y rfl
      exact (hh.quotient_le π y).trans (rev y))
  have h₃ := (hh.quotient hπ).logDet_le_add r hq q
  rw [logDet_diff_basis hg hh c d, ← i.range.finrank_quotient_add_finrank,
    LinearMap.finrank_range_of_inj hi, Nat.cast_add, add_sub_cancel_right]
  linear_combination h₁ + h₂ + h₃

end

section Triangular

variable {P K : Type*} [Field K] [System P K] {v : P}
    {U : Type*} [AddCommGroup U] [Module K U]
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]

theorem det_one (b : Basis ι K U) (x : ι → U) (k : ι → α)
    (h : ∀ i j, k j ≤ k i → b.repr (x j) i = if j = i then 1 else 0) :
    b.det x = 1 := by
  have ht : (b.toMatrix x).BlockTriangular k := by
    intro i j hij
    rw [Basis.toMatrix_apply, h i j hij.le,
      ite_eq_right (fun e ↦ hij.ne (congrArg k e))]
  rw [Basis.det_apply, ht.det]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  have he : (b.toMatrix x).toSquareBlock k a = 1 := by
    ext i j
    change (b.toMatrix x) i.val j.val = _
    rw [Basis.toMatrix_apply, h _ _ (by rw [i.property,j.property]), Matrix.one_apply]
    simp [Subtype.val_inj, eq_comm]
  rw [he, Matrix.det_one]

variable {I : Type*} [Fintype I]

theorem logDet_diff_lift [FiniteDimensional K U] (hv : ¬ IsArch v)
    {g : (I → U) → ℝ} (hg : IsGauge v g) {h : U → ℝ} (hh : IsGauge v h)
    (b : Basis ι K (I → U)) (k : I → α) (r : ℝ)
    (lift : ∀ (i : I) (x : U), ∃ y : I → U,
      y i = x ∧ (∀ j, j ≠ i → k i ≤ k j → y j = 0) ∧ g y ≤ exp r * h x) :
    logDet v g b - logDet v (copies h) b ≤ finrank K (I → U) * r := by
  classical
  apply le_of_small_loss (finrank K (I → U))
  intro ε hε
  obtain ⟨a,ha⟩ := hh.exists_auerbach hε
  let J := Σ _ : I, Fin (finrank K U)
  let c : Basis J K (I → U) := Pi.basis fun _ ↦ a
  rw [logDet_diff_basis hg hh.copies b c]
  choose y e z hle using fun j : J ↦ lift j.1 (a j.2)
  have hd : c.det y = 1 := by
    refine det_one _ _ (fun j ↦ k j.1) ?_
    rintro ⟨i,m⟩ ⟨j,n⟩ hij
    change (a.repr (y ⟨j,n⟩ i)) m = _
    by_cases he : i = j
    · subst j
      rw [show y ⟨i,n⟩ i = a n from e ⟨i,n⟩]
      simp [J, Finsupp.single_apply]
    · rw [z _ _ he hij]
      simp [J, Ne.symm he]
  obtain ⟨y,rfl⟩ := exists_basis_det (x := y) c (by rw [hd]; exact one_ne_zero)
  have he := (hg.logDet_le_frameCost c y)
  rw [frameCost, hd, map_one, log_one, sub_zero] at he
  have he' := he.trans (Finset.sum_le_sum (fun j _ ↦
    log_le_of_le_exp_mul (hg.pos (y.ne_zero j)) (hle j)))
  have hq := le_logDet_of_repr (v := v) (g := copies h)
    c (fun j ↦ log (h (a j.2)) - ε) (fun x j ↦ by
      rw [neg_sub]
      exact (ha.repr_le hh (x j.1) j.2).trans
        (mul_le_mul_of_nonneg_left (le_copies _ _ _) (exp_pos _).le))
  rw [arch_eq_zero hv, mul_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ← Module.finrank_eq_card_basis c, nsmul_eq_mul] at hq
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Module.finrank_eq_card_basis c, nsmul_eq_mul] at he'
  linear_combination he' + hq

end Triangular

section Lead

variable {P K : Type*} [Field K] [System P K] {v : P}
    {I : Type*} [DecidableEq I] [Fintype I]
    {U : Type*} [AddCommGroup U] [Module K U]
    {g : (I → U) → ℝ} {h : U → ℝ}

/-- A leading-term bound plus a forward bound gives a reverse bound
(with dimension cost depending only on the number of copies). -/
theorem reverse_lead (hv : ¬ IsArch v) (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    {C D : ℝ} (hc : 1 ≤ C) (hd : 1 ≤ D)
    (upper : ∀ x, g x ≤ D * copies h x)
    (lead : ∀ x, x ≠ 0 → ∃ i, x i ≠ 0 ∧ h (x i) ≤ C * g x)
    (x) : copies h x ≤ (D*C) ^ Fintype.card I * g x := by
  have hcd : 1 ≤ D*C := one_le_mul_of_one_le_of_one_le hd hc
  have dp : 0 ≤ D := zero_le_one.trans hd
  have p : 0 ≤ D*C := zero_le_one.trans hcd
  suffices aux : ∀ s : Finset I, (∀ i ∉ s, x i = 0) →
      copies h x ≤ (D*C) ^ s.card * g x by
    exact aux Finset.univ (by simp)
  intro s
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    intro hs
    by_cases hz : x = 0
    · rw [hz, hh.copies.map_zero, hg.map_zero, mul_zero]
    obtain ⟨i,hi,hi'⟩ := lead x hz
    have his : i ∈ s := by_contra fun h ↦ hi (hs i h)
    let y : I → U := Pi.single i (x i)
    have hy : copies h y ≤ C * g x := by rw [hh.copies_single]; exact hi'
    have he : g (x-y) ≤ (D*C) * g x := by
      rw [sub_eq_add_neg]
      apply (hg.nonarch hv _ _).trans
      rw [hg.map_neg]
      exact max_le (le_mul_of_one_le_left (hg.nonneg x) hcd)
        ((upper y).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy dp))
    have hl : copies h (x-y) ≤ (D*C) ^ s.card * g x := by
      rw [← Finset.card_erase_add_one his, pow_succ, mul_assoc]
      refine (ih _ (Finset.erase_ssubset his) (x-y) ?_).trans
        (mul_le_mul_of_nonneg_left he (pow_nonneg p _))
      intro j hj
      by_cases hji : j = i
      · simp [y,hji]
      · simp [y,hji,hs j (fun h ↦ hj (Finset.mem_erase.mpr ⟨hji,h⟩))]
    conv_lhs => rw [← sub_add_cancel x y]
    refine (hh.copies.nonarch hv _ _).trans (max_le hl (hy.trans ?_))
    apply mul_le_mul_of_nonneg_right _ (hg.nonneg _)
    rw [← Finset.card_erase_add_one his, pow_succ]
    exact (le_mul_of_one_le_left (zero_le_one.trans hc) hd).trans
      (le_mul_of_one_le_left p (one_le_pow₀ hcd))

end Lead

section BaseChange

open TensorProduct

variable {k P K : Type*} [Field k] [System P k]
    [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra k K]
    {U : Type*} [AddCommGroup U] [Module k U]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [IsUltrametricDist K] in
theorem base_det (b a : Basis ι k U) :
    (b.baseChange K).det (a.baseChange K) = algebraMap k K (b.det a) := by
  rw [Basis.det_apply, Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, Basis.baseChange_repr_tmul, Algebra.smul_def]

variable {v : P} (ext : ∀ a, ‖algebraMap k K a‖ = abv v a)
    {g : U → ℝ} {G : K ⊗[k] U → ℝ}
    (comp : ∀ x, G (1 ⊗ₜ x) = g x)
include ext comp in
theorem logDet_extend_le (hG : IsGauge (spot K) G) (b : Basis ι k U) :
    logDet (spot K) G (b.baseChange K) ≤ logDet v g b := by
  refine le_logDet fun a ↦ (hG.logDet_le_frameCost _ (a.baseChange K)).trans ?_
  simp [frameCost, base_det, ext, comp]

open Polynomial

/-- No cancellation in concatenation. -/
def Blocks (g : U → ℝ) (G : K ⊗[k] U → ℝ) (z : K) : Prop :=
  ∀ r (x : ℕ → U) i, i < r → g (x i) ≤ G (∑ j ∈ Finset.range r, (z ^ j) ⊗ₜ x j)

omit [IsUltrametricDist K] [DecidableEq ι] in
/-- Polynomial homogeneity argument: to prove an inequality on K coefficients,
it suffices to check polynomial coefficients. -/
theorem induction_gauss {z : K} (hz : IsGauss (algebraMap k K) z)
    (hd : DenseRange hz.evalRat) (S : Set (ι → K)) (hc : IsClosed S)
    (hom : ∀ t : K, t ≠ 0 → ∀ x, t • x ∈ S → x ∈ S)
    (poly : ∀ f : ι → k[X], (fun i ↦ (f i).eval₂ (algebraMap k K) z) ∈ S)
    (x : ι → K) : x ∈ S := by
  refine (DenseRange.piMap (fun _ : ι ↦ hd)).induction_on x hc (fun f ↦ ?_)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors k[X]) f
  choose p hp using hb
  refine hom ((b : k[X]).eval₂ (algebraMap k K) z)
    ((map_ne_zero_iff _ hz.eval_injective).mpr (nonZeroDivisors.ne_zero b.property))
    _ ?_
  convert poly p using 1
  funext i
  rw [Pi.smul_apply, smul_eq_mul, ← hz.evalRat_polynomial, ← hz.evalRat_polynomial,
    hp, Algebra.smul_def, map_mul]
  rfl

variable (hg : IsGauge v g) (hG : IsSeminorm (spot K) G)
    {z : K} (hz : IsGauss (algebraMap k K) z)
    (hd : DenseRange hz.evalRat) (bl : Blocks g G z)

include ext hG hz hd bl

theorem extend_coord (b : Basis ι k U) (i : ι) (r : ℝ)
    (h : ∀ x, abv v (b.repr x i) ≤ exp r * g x)
    (y : K ⊗[k] U) :
    ‖(b.baseChange K).repr y i‖ ≤ exp r * G y := by
  let a := b.baseChange K
  conv_rhs => rw [← a.sum_repr y]
  refine induction_gauss hz hd {x | ‖x i‖ ≤ exp r * G (∑ j, x j • a j)} ?_ ?_ ?_
    (a.repr y)
  · exact isClosed_le (continuous_apply i).norm
      (continuous_const.mul (hG.continuous_combo _))
  · intro t ht x
    simp only [Set.mem_ofPred, Pi.smul_apply, smul_eq_mul, norm_mul, mul_smul,
      ← Finset.smul_sum, hG.smul, spot_apply, mul_left_comm (exp r) ‖t‖]
    exact fun h ↦ le_of_mul_le_mul_left h (norm_pos_iff.mpr ht)
  · intro f
    rw [Set.mem_ofPred, hz.norm_eval_le_iff]
    intro n
    obtain ⟨m,hm⟩ := (Set.finite_range (fun i ↦ (f i).natDegree)).bddAbove
    let N := m + n + 1
    have hf (i) : (f i).natDegree < N := by
      have : (f i).natDegree ≤ m := hm ⟨i,rfl⟩
      omega
    let x d := ∑ j, (f j).coeff d • b j
    have he : ∑ j, (f j).eval₂ (algebraMap k K) z • a j =
        ∑ d ∈ Finset.range N, (z ^ d) ⊗ₜ x d := by
      simp only [eval₂_eq_sum_range' _ (hf _), Finset.sum_smul, x, tmul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [a]
      rw [Basis.baseChange_apply, smul_tmul', ← smul_tmul, smul_eq_mul, mul_one, Algebra.smul_def]
    have hn : b.repr (x n) i = (f i).coeff n := by simp [x, Finsupp.single_apply]
    rw [he, ext, ← hn]
    exact (h _).trans (mul_le_mul_of_nonneg_left (bl N x n (by omega)) (exp_pos _).le)

include hg

theorem extend_isGauge (b : Basis ι k U) : IsGauge (spot K) G := by
  obtain ⟨c,h⟩ := hg.lower_basis b
  exact isGauge_of_basis hG (b.baseChange K) c
    (fun x i ↦ extend_coord ext hG hz hd bl b i c (h := fun y ↦ h y i) x)

theorem le_extend_logDet (b : Basis ι k U) :
    logDet v g b ≤ logDet (spot K) G (b.baseChange K) := by
  have hG' := extend_isGauge ext hg hG hz hd bl b
  apply le_of_small_loss (Fintype.card ι)
  intro ε hε
  obtain ⟨a,ha⟩ := exists_frame v g b hε
  have hau := hg.auerbach ha
  have h := le_logDet_of_repr (v := spot K) (g := G)
    (a.baseChange K) (fun i ↦ log (g (a i)) - ε) (fun x i ↦ by
      rw [neg_sub]
      exact extend_coord ext hG hz hd bl a i _ (fun y ↦ hau.repr_le hg y i) x)
  rw [arch_eq_zero (spot_fin K), mul_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h
  rw [hg.logDet_change a, hG'.logDet_change (a.baseChange K), base_det, spot_apply, ext]
  linear_combination hg.logDet_le_sum a + h

end BaseChange

section Tower

open TensorProduct

variable {k P K : Type*} [Field k] [System P k]
    [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra k K]
    {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : P}

theorem IsSeminorm.underSpot (ext : ∀ a, ‖algebraMap k K a‖ = abv v a)
    {G : V → ℝ} (hG : IsSeminorm (spot K) G) :
    IsSeminorm v G where
  nonneg := hG.nonneg
  add_le := hG.add_le
  smul a x := by
    rw [← IsScalarTower.algebraMap_smul K a, hG.smul, spot_apply, ext]
  nonarch _ := hG.nonarch (spot_fin K)

/-- Pull a determinant gap back to a subspace over the smaller field.
Assumes blocks concatenate for G, while H can be arbitrary (with reverse
inequality). -/
theorem logDet_pull (ext : ∀ a, ‖algebraMap k K a‖ = abv v a)
    {G H : V → ℝ} (hG : IsGauge (spot K) G) (hH : IsGauge (spot K) H)
    (i : U →ₗ[k] V) (hg : IsGauge v (fun x ↦ G (i x)))
    {z : K} (hz : IsGauss (algebraMap k K) z) (hd : DenseRange hz.evalRat)
    (bl : ∀ n (x : ℕ → U) j, j < n →
      G (i (x j)) ≤ G (∑ d ∈ Finset.range n, z ^ d • i (x d)))
    (r : ℝ) (rev : ∀ x, H x ≤ exp r * G x)
    (b : Basis ι k U) (c : Basis κ K V) :
    logDet v (fun x ↦ G (i x)) b - logDet v (fun x ↦ H (i x)) b ≤
      logDet (spot K) G c - logDet (spot K) H c +
        ((finrank K V : ℝ) - finrank k U) * r := by
  let s := i.liftBaseChange K
  have hbs : Blocks (fun x ↦ G (i x)) (fun x ↦ G (s x)) z := by
    intro n x j hj
    simpa only [map_sum, s, LinearMap.liftBaseChange_tmul] using bl n x j hj
  have hs := hG.toIsSeminorm.comp s
  have he := extend_isGauge ext hg hs hz hd hbs b
  have hi : Injective s := (injective_iff_map_eq_zero s).mpr fun x hx ↦
    (he.zero_iff x).mp (by rw [hx, hG.map_zero])
  have l₁ := le_extend_logDet ext hg hs hz hd hbs b
  have l₂ := logDet_extend_le (g := fun x ↦ H (i x))
    ext (by simp [s]) (hH.comp hi) b
  rw [Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis (b.baseChange K)]
  exact (sub_le_sub l₁ l₂).trans
    (logDet_diff_sub (spot_fin K) hG hH hi _ c r rev)

end Tower
end OAI.NumberTheory.Transcendence.Arith.Gauge

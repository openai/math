module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Theory
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Uniform

/-!
# Scale estimates for the real periods
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix Compression
open scoped Matrix.Norms.Operator

variable (p : ℕ) [Fact p.Prime]
variable (ι : Type) [Fintype ι] [DecidableEq ι]

def scale : GL ι ℚ :=
  GeneralLinearGroup.scalar ι (Units.mk0 p (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

variable {p ι}

lemma scale_val : (scale p ι).val = p := by
  change Matrix.scalar ι (p : ℚ) = _
  rw [map_natCast]

lemma away_scale (Λ : Period ι) : Λ.Away Λ p (scale p ι) := by
  intro q _ hq
  ext x
  obtain ⟨x,rfl⟩ := (lin (castQ ℚ_[q] (scale p ι) * Λ.fin q)).surjective x
  rw [mem_lat, LinearEquiv.symm_apply_apply, mem_lat, lin_mul, lin_apply]
  change _ ↔ ‖(lin _).symm ((algebraMap ℚ ℚ_[q]).mapMatrix _ *ᵥ _)‖ ≤ _
  have he : ‖(p : ℚ_[q])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes Fact.out Fact.out).mpr hq)
  rw [scale_val, map_natCast, natCast_mulVec, map_smul,
    LinearEquiv.symm_apply_apply, norm_smul, he, one_mul]

omit [Fact p.Prime] in
lemma Away.zpow {Λ : Period ι} {d : GL ι ℚ} (h : Λ.Away Λ p d) (k : ℤ) :
    Λ.Away Λ p (d ^ k) := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero]; exact Away.refl _
  | succ _ ih => rw [zpow_add_one]; exact ih.mul h
  | pred _ ih => rw [zpow_sub_one]; exact ih.mul h.symm

lemma match_scale (Λ : Period ι) (g : GL ι ℚ_[p]) (k : ℤ) :
    (Λ.atP g).Match (Λ.atP (uniform p ι ^ k * g)) (scale p ι ^ k) := by
  apply ((away_scale Λ).zpow k).atP
  have e : castQ ℚ_[p] (scale p ι) = uniform p ι :=
    Units.ext (by
      rw [uniform_val]
      change (algebraMap _ _).mapMatrix _ = _
      rw [scale_val, map_natCast])
  rw [map_zpow,e]

lemma trans_scale (Λ : Period ι) (k : ℤ) :
    (Λ.trans Λ (scale p ι ^ k)).val = (p : ℝ) ^ k • (1 : Matrix ι ι ℝ) := by
  let u : ℝˣ := Units.mk0 p (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have e : castQ ℝ (scale p ι) = GeneralLinearGroup.scalar ι u := by
    apply Units.ext
    change (algebraMap _ _).mapMatrix _ = Matrix.scalar ι (p : ℝ)
    rw [scale_val, map_natCast, map_natCast]
  rw [trans, map_zpow, e, ← map_zpow, ← GeneralLinearGroup.scalar_commute,
    mul_inv_cancel_right]
  change Matrix.scalar ι _ = _
  rw [Units.val_zpow_eq_zpow_val, scalar_apply]
  ext i j
  simp [diagonal_apply, one_apply, u]

lemma norm_trans_scale (Λ : Period ι) (k : ℤ) :
    ‖(Λ.trans Λ (scale p ι ^ k)).val‖ ≤ (p : ℝ) ^ k.natAbs := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  rw [trans_scale, norm_smul]
  rcases isEmpty_or_nonempty ι with h|h
  · simp [show (1 : Matrix ι ι ℝ) = 0 from Subsingleton.elim _ _]
  · rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity), ← zpow_natCast]
    exact zpow_right_mono₀ hp (by omega)

lemma Thick.scale {Λ : Period ι} {g : GL ι ℚ_[p]} {K} (h : (Λ.atP g).Thick K) (k : ℤ) :
    (Λ.atP (uniform p ι ^ k * g)).Thick (K * p ^ k.natAbs) := by
  rw [mul_comm]
  refine (match_scale Λ g k).thick (norm_trans_scale Λ k) ?_ h
  rw [trans_atP, ← trans_inv, ← zpow_neg, ← Int.natAbs_neg k]
  exact norm_trans_scale Λ (-k)

variable (ι)

lemma bounded_vol (K : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Λ : Period ι}, Λ.Thick K →
      Λ.ml.vol ≤ C ∧ 1 ≤ Λ.ml.vol * C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Matrix ι ι ℝ) K).exists_bound_of_continuousOn
    continuous_id.matrix_det.continuousOn
  refine ⟨max 1 C, by positivity, ?_⟩
  rintro Λ ⟨g,hg,h₁,h₂⟩
  rw [hg.vol, det_lin]
  have bd (x : GL ι ℝ) (hx : ‖x.val‖ ≤ K) : |(x.det : ℝ)| ≤ max 1 C :=
    (hC x.val (by simpa using hx)).trans (le_max_right ..)
  rw [show Nat.card Unit = 1 by simp, Nat.cast_one, one_mul]
  refine ⟨bd _ h₁, ?_⟩
  have hh := mul_le_mul_of_nonneg_left (bd _ h₂) (abs_nonneg (g.det : ℝ))
  rwa [← abs_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, abs_one] at hh

variable {ι}

lemma lat_pow_le_of_card {g b : GL ι ℚ_[p]} {n : ℕ}
    (h : Nat.card (Rel g b) ≤ p ^ n) :
    lat (uniform p ι ^ n * g) ≤ lat b := by
  intro x hx
  obtain ⟨x,rfl⟩ := (lin (uniform p ι ^ n * g)).surjective x
  rw [mem_lat, LinearEquiv.symm_apply_apply] at hx
  let y : lat g := ⟨lin g x, by rwa [mem_lat, LinearEquiv.symm_apply_apply]⟩
  rw [lin_mul, lin_apply, Units.val_pow_eq_pow_val, uniform_val,
    ← Nat.cast_pow, natCast_mulVec, Nat.cast_smul_eq_nsmul]
  change (p ^ n • y).val ∈ _
  rw [← digit_eq_zero, map_nsmul]
  obtain ⟨k,hk⟩ := Digit.PPower.card p (Rel g b)
  rw [hk, pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt] at h
  apply Digit.PPower.kill_mono h
  let := Fintype.ofFinite (Rel g b)
  rw [← hk, Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero

variable (p ι)

lemma lat_gap (K : ℝ) :
    ∃ n : ℕ, ∀ {Λ : Period ι} {g b : GL ι ℚ_[p]}, lat b ≤ lat g →
      (Λ.atP g).Thick K → (Λ.atP b).Thick K → lat (uniform p ι ^ n * g) ≤ lat b := by
  obtain ⟨C,hC,bd⟩ := bounded_vol ι K
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C*C)
    (show (1 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)
  refine ⟨n, fun {Λ g b} h hg hb => lat_pow_le_of_card ?_⟩
  have hv := (Λ.mark_valid g b).vol_J0
  rw [mark_J0 _ h, mark_J] at hv
  have hh := calc
    (Nat.card (Rel g b) : ℝ) ≤ Nat.card (Rel g b) * ((Λ.atP g).ml.vol * C) :=
      le_mul_of_one_le_right (by positivity) (bd hg).2
    _ = (Λ.atP b).ml.vol * C := by rw [hv, mul_assoc]
    _ ≤ (p : ℝ)^n := (mul_le_mul_of_nonneg_right (bd hb).1 hC.le).trans hn.le
  exact_mod_cast hh

end OAI.NumberTheory.Langlands.LatticeModifications.Period

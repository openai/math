module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Remainder
public import OAI.NumberTheory.Langlands.WDSize
public import OAI.ArithmeticGeometry.Langlands.WeilHeightFacts.WeilHeightAPI
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox

/-!
# Small relations force integral bounded spectrum

All the powers are expressed on one fixed number field.
Apply each absolute value to arbitrarily late relations, using
that their denominators are subexponential.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open _root_.NumberField Real

variable {E L : Type} [Field E] [NumberField E] [Field L]

namespace Relations

open ArithmeticGeometry.Langlands

variable {ι : E →+* L} {x : L} {m : ℕ} {S : Set ℝ}

/-- Descend the recurrence from a larger coefficient field. -/
lemma of_map {K : Type} [Field K] (j : L →+* K)
    (h : Relations (j.comp ι) (j x) m S) : Relations ι x m S := by
  intro ε hε N
  obtain ⟨k, d, e, f, hk, hd, he, eq⟩ := h ε hε N
  exact ⟨k, d, e, f, hk, hd, he, j.injective (by simpa using eq)⟩

open Polynomial in
lemma algebraic [Algebra E L] (h : Relations (algebraMap E L) x m S) :
    IsAlgebraic E x := by
  obtain ⟨k, d, e, f, hk, _, _, eq⟩ := h 1 zero_lt_one m
  let p := ∑ i, C (f i).value * X ^ (i.val)
  have coeff : p.coeff k = 0 := by
    rw [show p = _ from rfl, finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ => by simp [(i.isLt.trans_le hk).ne.symm]
  refine ⟨X ^ k - p, sub_ne_zero.mpr ?_, by simpa [p, sub_eq_zero] using eq⟩
  intro hx
  simp [← hx] at coeff

variable [WeilHeightFacts]

section
variable [NumberField L]

local notation "D" => (Module.finrank ℚ L : ℝ)

private lemma lower (ι : E →+* L) (v : Place L)
    (z : 𝓞 E) (nz : z ≠ 0) {B : ℝ} (hB : 0 ≤ B) (hz : house (z : E) ≤ exp B) :
    exp (-(D * B)) ≤ v.abv (ι z) := by
  have nz' : ι z ≠ 0 := (map_ne_zero ι).mpr (by exact_mod_cast nz)
  have nz'' : 0 < v.abv (ι z) := v.abv.pos nz'
  rw [← le_log_iff_exp_le nz'']
  have cost : weilHeight (ι z) ≤ B := by
    rw [WeilHeightFacts.weilHeight_map]
    refine (WeilHeightFacts.weilHeight_le_house z.prop).trans ?_
    rw [log_le_iff_le_exp (by positivity)]
    exact max_le (one_le_exp hB) hz
  exact neg_le.mp (le_trans (neg_le_abs _)
    ((WeilHeightFacts.place_le_weilHeight ..).trans (by gcongr)))

/-- Apply a place to the relations. -/
private lemma rate (h : Relations ι x m S) (v : Place L) (s : ℝ)
    (small : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ {e}, (∀ t ∈ S, e ≤ (t+ε)*k) →
      ∀ z : 𝓞 E, house (z : E) ≤ exp e → v.abv (ι z) ≤ exp ((s+ε)*k)) :
    v.abv x ≤ exp s := by
  suffices ∀ b > s, v.abv x ≤ exp b by
    by_contra! h
    obtain ⟨b, hb, hb'⟩ := exists_between ((lt_log_iff_exp_lt (LT.lt.trans (exp_pos _) h)).mpr h)
    exact (this b hb).not_gt ((lt_log_iff_exp_lt (LT.lt.trans (exp_pos _) h)).mp hb')
  intro b hb
  let ε := (b - s) / (D + 2)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  let C := ∑ i : Fin m, v.abv (x ^ i.val)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  obtain ⟨k, d, e, f, hk, hd, he, eq⟩ := h ε hε (N+1)
  let T := (b-ε)*k
  have coeff (p : Pair E d e) : v.abv (ι p.value) ≤ exp T := by
    have lo := lower ι v p.den p.ne (B := ε*k) (by positivity)
      (p.small.trans (exp_le_exp.mpr hd))
    apply le_of_mul_le_mul_right _ ((exp_pos _).trans_le lo)
    rw [← map_mul, ← map_mul, p.mul_den]
    apply (small k ε hε he _ p.bound).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left lo (exp_pos T).le)
    rw [← exp_add, exp_le_exp]
    have aux : ε * (D+2) = b-s := div_mul_cancel₀ _ (by positivity)
    dsimp only [T]
    exact le_of_eq (by linear_combination (k:ℝ) * aux)
  apply le_of_pow_le_pow_left₀ (show k ≠ 0 by omega) (exp_pos _).le
  rw [← map_pow, eq]
  apply (v.abv.sum_le ..).trans
  calc
    _ ≤ exp T * C := by
      unfold C
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_mul]
      exact mul_le_mul_of_nonneg_right (coeff _) (v.abv.nonneg _)
    _ ≤ exp T * exp (k*ε) := by
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      apply le_trans _ (add_one_le_exp _)
      have hk' : (N:ℝ) ≤ k := by exact_mod_cast (show N ≤ k by omega)
      exact le_trans ((div_le_iff₀ hε).mp (hN.le.trans hk')) (by linarith)
    _ = _ := by
      rw [← exp_add, ← exp_nat_mul]
      dsimp only [T]
      ring_nf

private lemma spectral_nf (h : Relations ι x m S) :
    IsIntegral ℤ x ∧ ∀ s ∈ S, AllNormLe x (exp s) := by
  constructor
  · have local_bound (v : FinPlace L) : v.toPlace.abv x ≤ 1 := by
      rw [← exp_zero]
      refine h.rate _ _ (fun k ε hε _ _ z _ => ?_)
      apply le_trans _ (one_le_exp_iff.mpr (by positivity))
      exact v.abv_int_le_one ⟨_, z.prop.map ι.toIntAlgHom⟩
    obtain ⟨y, rfl⟩ := FinPlace.integral_of_forall x local_bound
    exact y.prop
  intro s hs
  refine allNormLe_iff.mpr fun σ => ?_
  let v := InfinitePlace.mk σ
  change v x ≤ _
  rw [← Place.abv_infinite]
  refine h.rate _ _ (fun k ε _ _ he z hz => ?_)
  rw [Place.abv_infinite]
  exact (norm_embedding_le_house _ (σ.comp ι)).trans (hz.trans (exp_le_exp.mpr (he s hs)))

end

open IntermediateField in
theorem spectral [CharZero L] (h : Relations ι x m S) :
    IsIntegral ℤ x ∧ ∀ s ∈ S, AllNormLe x (exp s) := by
  let := ι.toAlgebra
  have alg := algebraic (E := E) h
  let M := E⟮x⟯
  have : FiniteDimensional E M := adjoin.finiteDimensional alg.isIntegral
  have := NumberField.of_module_finite E M
  let y : M := ⟨x, mem_adjoin_simple_self E x⟩
  have r : Relations (algebraMap E M) y m S := of_map M.val.toRingHom h
  obtain ⟨i, a⟩ := r.spectral_nf
  exact ⟨i.map M.val, fun s hs => (a s hs).map M.val⟩

end Relations

end OAI.NumberTheory.Langlands.WeightMonodromy.LT

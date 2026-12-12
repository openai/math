module

public import OAI.NumberTheory.Transcendence.Deep.N.Kummer
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Depth in the Kummer tower

Supplies the finite precision result of paper 1, §N: bounded inverse
trace norm at linear depth. The abstract engine is in `Frobenius`.
-/

namespace OAI.NumberTheory.Transcendence.Deep.N

open Ultrametric IntermediateField Module Polynomial
open scoped Ultrametric.SubfieldInstances

variable {p : ℕ} [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p
local notation "δ" => (p : ℝ)⁻¹

def Liftable (S : IntermediateField K Ω) (x : Ω) : Prop :=
  ∃ a ∈ S, ‖a‖ ≤ 1 ∧ ‖a ^ p - x‖ ≤ δ

namespace Liftable

open IsUltrametricDist

variable {S : IntermediateField (PX.K p) (PX.C p)} {x y : PX.C p}

lemma near {z : Ω} {r : ℝ} (hx : ‖x - y‖ ≤ r) (hy : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r := by
  rw [← sub_add_sub_cancel x y z]
  exact (norm_add_le_max ..).trans (max_le hx hy)

lemma of_near (hx : Liftable S x) (hy : ‖x - y‖ ≤ δ) : Liftable S y :=
  let ⟨a,ha,h₁,h⟩ := hx
  ⟨a,ha,h₁,near h hy⟩

lemma one_bound (hx : ‖x - y‖ ≤ δ) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  rw [← sub_add_cancel x y]
  exact (norm_add_le_max ..).trans (max_le
    (hx.trans (inv_lt_one_of_one_lt₀ (one_lt_p p)).le) hy)

lemma power (hx : x ∈ S) (h : ‖x‖ ≤ 1) : Liftable S (x ^ p) :=
  ⟨x,hx,h,by simp⟩

lemma one : Liftable S 1 :=
  by simpa using power S.one_mem (norm_one.trans_le le_rfl)

lemma sum {ι : Type*} [Fintype ι] (f : ι → Ω) (h : ∀ i, Liftable S (f i)) :
    Liftable S (∑ i, f i) := by
  choose a ha hn he using h
  refine ⟨∑ i, a i, S.sum_mem fun i _ => ha i,
    norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i _ => hn i), near (y := ∑ i, a i ^ p) ?_ ?_⟩
  · simpa [norm_p] using norm_sum_pow_sub (prime p) zero_le_one a hn
  · rw [← Finset.sum_sub_distrib]
    exact norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i _ => he i)

lemma mul (hx : Liftable S x) (hy : Liftable S y) : Liftable S (x * y) := by
  obtain ⟨a,ha,ha₁,hax⟩ := hx
  obtain ⟨b,hb,hb₁,hby⟩ := hy
  refine ⟨_, S.mul_mem ha hb, ?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb₁).trans ha₁
  rw [mul_pow]
  apply near (y := a^p * y)
  · rw [← mul_sub, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha₁)).trans hby
  · have hy : ‖y‖ ≤ 1 :=
      one_bound (by rw [norm_sub_rev]; exact hby)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb₁)
    rw [← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hax

lemma pow (hx : Liftable S x) (i : ℕ) : Liftable S (x ^ i) := by
  induction i with
  | zero => simpa using (one (S := S))
  | succ i ih => rw [pow_succ]; exact ih.mul hx

lemma inv (hx : Liftable S x) (hx₁ : ‖x‖ = 1) : Liftable S (x⁻¹) := by
  obtain ⟨a,ha,_,h⟩ := hx
  have he : ‖a^p‖ = ‖-x‖ :=
    norm_eq_of_add_norm_lt_max <| lt_max_of_lt_right <|
      (by
        rw [← sub_eq_add_neg]
        rw [norm_neg,hx₁]
        exact h.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_p p)))
  rw [norm_neg,hx₁] at he
  have ha₁ := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne p)).mp ((norm_pow ..).symm.trans he)
  refine ⟨_, S.inv_mem ha, by simp [ha₁], ?_⟩
  rw [inv_pow, inv_sub_inv' (norm_pos_iff.mp (he.symm ▸ zero_lt_one))
      (norm_pos_iff.mp (hx₁.symm ▸ zero_lt_one)),
    norm_mul, norm_mul, norm_inv, norm_inv, he, hx₁, inv_one, one_mul, mul_one,
    norm_sub_rev]
  exact h

lemma qp (a : ℚ_[p]) (ha : ‖algebraMap ℚ_[p] Ω a‖ ≤ 1) :
    Liftable S (algebraMap ℚ_[p] Ω a) := by
  rw [norm_algebraMap'] at ha
  obtain ⟨n,hn⟩ := PadicInt.denseRange_natCast.exists_dist_lt
    (⟨a, ha⟩ : ℤ_[p]) (show 0 < δ from inv_pos.mpr (zero_lt_one.trans (one_lt_p p)))
  have h : Liftable S n := by
    simpa using sum (S := S) (fun _ : Fin n => 1) (fun _ => one)
  refine h.of_near ?_
  rw [← map_natCast (algebraMap ℚ_[p] Ω), ← map_sub, norm_algebraMap',
    ← dist_eq_norm, dist_comm]
  change dist a ((n : ℤ_[p]) : ℚ_[p]) < _ at hn
  simpa using hn.le

lemma rat (q : ℚ) (hq : ‖algebraMap ℚ Ω q‖ ≤ 1) : Liftable S (algebraMap ℚ Ω q) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ_[p]] at *
  exact qp _ hq

local notation "ι" => algebraMap ℚ Ω

variable (hg : IsGauss (algebraMap ℚ (PX.C p)) x)

include hg in
lemma poly (hx : Liftable S x) (f : ℚ[X]) (hf : ‖f.eval₂ ι x‖ ≤ 1) :
    Liftable S (f.eval₂ ι x) := by
  rw [eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  exact sum _ fun i => (rat _ ((hg.norm_coeff_le f i).trans hf)).mul (hx.pow i)

lemma frac (hx : Liftable S x) (f : RatFunc ℚ) (hf : ‖hg.evalRat f‖ ≤ 1) :
    Liftable S (hg.evalRat f) := by
  have hd : f.denom.eval₂ ι x ≠ 0 :=
    (map_ne_zero_iff _ hg.eval_injective).mpr f.denom_ne_zero
  obtain ⟨i,hi⟩ := hg.norm_eval_eq_coeff f.denom
  let s := C (f.denom.coeff i)⁻¹
  have h₁ : ‖(s * f.denom).eval₂ ι x‖ = 1 := by
    rw [eval₂_mul, eval₂_C, map_inv₀, norm_mul, norm_inv, ← hi,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  have hs : s.eval₂ ι x ≠ 0 := by
    rw [eval₂_mul] at h₁
    exact left_ne_zero_of_mul (norm_pos_iff.mp (h₁.symm ▸ zero_lt_one))
  have he : hg.evalRat f = (s * f.num).eval₂ ι x / (s * f.denom).eval₂ ι x := by
    rw [eval₂_mul, eval₂_mul, mul_div_mul_left _ _ hs, ← hg.evalRat_polynomial,
      ← hg.evalRat_polynomial, ← map_div₀, f.num_div_denom]
  rw [he,norm_div,h₁,div_one] at hf
  rw [he,div_eq_mul_inv]
  exact (poly hg hx _ hf).mul ((poly hg hx _ h₁.le).inv h₁)

end Liftable

namespace Pair
variable (w : Pair p) (j : ℕ)

lemma transport (f : RatFunc ℚ) :
    (w.gx j).evalRat f = ((w.gy j).evalRat f : Ω) := by
  have he : (w.gx j).evalRat =
      (algebraMap (w.Y j) Ω).comp (w.gy j).evalRat := by
    apply Gauss.rat_ext
    · intro a; simp
    · rw [RingHom.comp_apply, IsGauss.evalRat_X, IsGauss.evalRat_X]
      rfl
  rw [he]; rfl

lemma lift_y (a : w.Y j) (ha : ‖a‖ ≤ 1) : Liftable (w.T (j+1)) a := by
  have hx : Liftable (w.T (j+1)) (w.x j) :=
    w.xsucc j ▸ Liftable.power (w.xmem (j+1)) (w.norm_x _).le
  obtain ⟨f,hf⟩ := (w.dense j).exists_dist_lt a
    (inv_pos.mpr (zero_lt_one.trans (one_lt_p p)))
  have h : ‖(w.gx j).evalRat f - (a : Ω)‖ ≤ δ := by
    rw [w.transport, ← dist_eq_norm, dist_comm]
    exact hf.le
  exact (hx.frac _ f (Liftable.one_bound h ha)).of_near h

theorem lift_all (hj : 0 < j) (a : Ω) (ha : a ∈ w.T j) (ha' : ‖a‖ ≤ 1) :
    Liftable (w.T (j+1)) a := by
  have hz : Liftable (w.T (j+1)) (w.z j) :=
    w.zsucc j ▸ Liftable.power (w.zmem (j+1)) (w.norm_z _).le
  obtain ⟨n,c,hc,rfl⟩ := w.exists_sum j ha hj ha'
  exact Liftable.sum _ fun i => (w.lift_y j _ (hc i)).mul (hz.pow i)

lemma scale :
    ∃ b ∈ w.T 3, 1 < ‖b‖ ^ p ∧ ‖b‖ ^ p < p := by
  let b := (w.z 3 - 1)⁻¹
  refine ⟨b, (w.T 3).inv_mem (sub_mem (w.zmem _) (one_mem _)), ?_⟩
  have he : ‖b‖ ^ Nat.totient (p^3) = p := by
    rw [norm_inv, inv_pow, (w.prim (2+1)).ultra_norm_sub_one_pow, norm_p, inv_inv]
  have hb : 1 < ‖b‖ := by
    by_contra! h
    exact (one_lt_p p).not_ge (he ▸ pow_le_one₀ (norm_nonneg _) h)
  refine ⟨one_lt_pow₀ hb (NeZero.ne p), he ▸ pow_lt_pow_right₀ hb ?_⟩
  rw [Nat.totient_prime_pow_succ (prime p) 2]
  exact (lt_self_pow₀ (prime p).one_lt (by decide : 1 < 2)).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (prime p).one_lt))

lemma root :
    ∃ c : ℝ, ‖(p : K)‖ ≤ c ∧ c < 1 ∧
      ∀ j ≥ 3, ∀ a ∈ w.T j, ∃ y ∈ w.T (j+1), ‖y ^ p - a‖ ≤ c * ‖a‖ := by
  obtain ⟨b,hb,h₁,h₂⟩ := w.scale
  have hp := zero_lt_one.trans (one_lt_p p)
  have h₀ := zero_lt_one.trans h₁
  rw [PX.norm_p]
  refine ⟨δ * ‖b‖ ^ p, le_mul_of_one_le_right (inv_nonneg.mpr hp.le) h₁.le,
    (inv_mul_lt_one₀ hp).mpr h₂, ?_⟩
  intro j hj a ha
  rcases eq_or_ne a 0 with rfl | hn
  · exact ⟨0, zero_mem _, by simp [zero_pow (NeZero.ne p)]⟩
  obtain ⟨n,hl,hu⟩ := exists_mem_Ioc_zpow (norm_pos_iff.mpr hn) h₁
  let d := b^(n+1)
  have he : ‖d ^ p‖ = (‖b‖ ^ p) ^ (n+1) := by
    rw [norm_pow, norm_zpow, ← zpow_natCast, ← zpow_natCast ‖b‖, ← zpow_mul, mul_comm, zpow_mul]
  have hd : d ∈ w.T j := (w.T j).toSubfield.zpow_mem (w.mono hj hb) _
  have hdn : 0 < ‖d ^ p‖ := he.symm ▸ zpow_pos h₀ _
  obtain ⟨y,hy,_,hy'⟩ := w.lift_all j (by omega) (a / d^p)
    ((w.T j).div_mem ha (pow_mem hd _)) (by
      rwa [norm_div, div_le_one hdn, he])
  refine ⟨y * d, mul_mem hy (w.Tsucc j hd), ?_⟩
  have hm : (y*d)^p - a = (y^p - a / d^p) * d^p := by
    rw [mul_pow, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.mp hdn)]
  rw [hm, norm_mul, he, zpow_add_one₀ h₀.ne', mul_assoc δ, mul_comm (‖b‖^p) ‖a‖]
  exact mul_le_mul hy' (mul_le_mul_of_nonneg_right hl.le h₀.le)
    (mul_nonneg (zpow_pos h₀ _).le h₀.le) (inv_nonneg.mpr hp.le)

end Pair

variable (p)

public lemma cast_bound (n : ℕ) (hn : 0 < n) : 1 ≤ n * ‖(n : K)‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn.ne'),
    Padic.valuation_natCast, zpow_neg, zpow_natCast,
    ← div_eq_mul_inv, one_le_div (pow_pos (zero_lt_one.trans (one_lt_p p)) _)]
  exact_mod_cast Nat.le_of_dvd hn (pow_padicValNat_dvd)

/-- The finite-depth bound for a vertical Gauss field. See also
`Ultrametric.bounded_traceGap_at_depth`. -/
public theorem depth (b : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∃ M : ℝ, 1 ≤ M ∧
      ∀ n : ℕ, 0 < n → ∀ j : ℕ, D * n ≤ j →
      ∀ J : IntermediateField K Ω, [FiniteDimensional K J] →
      finrank K J ≤ b ^ n → ∀ w : Pair p, supGap (w.T j) J ≤ M := by
  rcases isEmpty_or_nonempty (Pair p) with h | ⟨⟨w⟩⟩
  · exact ⟨1,Nat.zero_lt_one,1,le_rfl, fun _ _ _ _ _ _ _ w => isEmptyElim w⟩
  obtain ⟨c,h₁,h₂,h⟩ := w.root
  obtain ⟨D,M,hM⟩ := bounded_traceGap_at_depth (discrete p) (cast_bound p)
    (prime p) c h₁ h₂ w.T w.Tsucc _ w.degree_le 3 h b
  refine ⟨D+1,D.succ_pos,max M 1,le_max_right .., fun n hn j hj J _ hJ w' => ?_⟩
  rw [w'.independent j w]
  exact (hM n hn j ((Nat.mul_le_mul_right n D.le_succ).trans hj) J hJ).trans (le_max_left ..)

end OAI.NumberTheory.Transcendence.Deep.N

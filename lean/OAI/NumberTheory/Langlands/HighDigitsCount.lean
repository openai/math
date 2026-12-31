module

public import OAI.ArithmeticGeometry.Langlands.Codec.Digits
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import OAI.ArithmeticGeometry.Langlands.Packing
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomially many high tails

The elementary counting step of our derivation of `prop:powers`
(Paper 7) *from* spectral bounds with rationality.
We take as input a monic polynomial over a number ring all of
whose roots have house at most `R≥1`. The remainder coefficients
then satisfy growth at most a polynomial times `R^j`, as seen
easily by peeling off one root at a time in ℂ. Use packing at a
single finite place; after removing the low digits specified in the
proposition, the exact high tail in the global number ring has only
polynomially many possibilities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

open ArithmeticGeometry.Langlands
open Polynomial _root_.NumberField Module

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (c : Codec E K)

/-- `t_d(y)` at precision n. Use formula for all d, n. -/
def tail (n d : ℕ) (y : integers K) : Word K n :=
  Word.mk n y - c.red n (c.τ (Word.mk d y))

/-- Test with b input digits, tail above d, precision n. -/
def test (P : Polynomial (integers K)) (n b d j : ℕ)
    (x : Fin P.natDegree → Word K b) : Word K n :=
  tail c n d (∑ i : Fin P.natDegree, (X ^ j %ₘ P).coeff i.val * c.int (c.τ (x i)))

def count (P : Polynomial (integers K)) (n b d j : ℕ) : ℕ :=
  (Set.range (test c P n b d j)).ncard

/-- Step `δ/k * log_p R`. -/
def slope (E K : Type) [Field E] [NumberField E] [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (R : ℝ) : ℝ :=
  finrank ℚ E / (absDegree K : ℝ) * Real.logb ((resChar K).val : ℝ) R

def TestCut (P : Polynomial (integers K)) (R : ℝ) (b d j : ℕ) : Prop :=
  (j = P.natDegree ∧ d = b) ∨ d = b + ⌈slope E K R * j⌉₊

/-- Polynomial bound valid for either test. -/
def Counts (P : Polynomial (integers K)) (R : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ k : ℕ, ∀ n b d j, TestCut (E := E) P R b d j →
    (count c P n b d j : ℝ) ≤ A * (j + 1 : ℝ) ^ k

/-! ## Peeling off a root -/

variable {R : ℝ}

private lemma peel {F G : ℂ[X]} (hF : F.Monic) (hG : G.Monic) (p : ℂ[X]) :
    F * p %ₘ (F * G) = F * (p %ₘ G) := by
  have d : F * G ∣ F * (p %ₘ G) - F * p := by
    rw [← mul_sub]
    exact mul_dvd_mul_left F (dvd_modByMonic_sub p G)
  rw [← modByMonic_eq_of_dvd_sub (hF.mul hG) d]
  apply (modByMonic_eq_self_iff (hF.mul hG)).mpr
  rw [degree_mul, degree_mul]
  exact WithBot.add_lt_add_left (degree_ne_bot.mpr hF.ne_zero) (degree_modByMonic_lt p hG)

private lemma recurse {P Q : ℂ[X]} {a : ℂ} (h : P = (X - C a) * Q) (hq : Q.Monic) (j : ℕ) :
    X ^ (j + 1) %ₘ P = C a * (X ^ j %ₘ P) + (X - C a) * (X ^ j %ₘ Q) := by
  subst P
  have e : X ^ (j + 1) = C a * X ^ j + (X - C a) * X ^ j := by ring
  rw [e, add_modByMonic, peel (monic_X_sub_C a) hq, C_mul', smul_modByMonic, C_mul']

private lemma coeff_step (hR : 1 ≤ R) {d j : ℕ} {a : ℂ} {p q : ℂ[X]}
    (ha : ‖a‖ ≤ R)
    (hp : ∀ k, ‖p.coeff k‖ ≤ 2 ^ (d + 1) * (j + 1 : ℝ) ^ (d + 1) * R ^ j)
    (hq : ∀ k, ‖q.coeff k‖ ≤ 2 ^ d * (j + 1 : ℝ) ^ d * R ^ j) (k) :
    ‖(C a * p + (X - C a) * q).coeff k‖ ≤
      2 ^ (d + 1) * ((j : ℝ) + 1 + 1) ^ (d + 1) * R ^ (j + 1) := by
  have hr : 0 < R := by linarith
  have hx : ‖(X * q).coeff k‖ ≤ R * (2 ^ d * (j + 1 : ℝ) ^ d * R ^ j) := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hR)
    cases k with
    | zero => simp; positivity
    | succ k => rw [coeff_X_mul]; exact hq k
  rw [sub_mul, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul]
  refine (norm_add_le ..).trans ?_
  refine (add_le_add le_rfl (norm_sub_le ..)).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul ha (hp k) (norm_nonneg _) hr.le)
    (add_le_add hx (mul_le_mul ha (hq k) (norm_nonneg _) hr.le))).trans ?_
  calc
    _ = 2 ^ (d + 1) * (((j : ℝ) + 1) ^ d * ((j : ℝ) + 1 + 1)) * R ^ (j + 1) := by ring
    _ ≤ _ := by rw [pow_succ ((j : ℝ) + 1 + 1)]; gcongr; linarith

theorem coeff_bound (hR : 1 ≤ R) {P : ℂ[X]} (hp : P.Monic)
    (hr : ∀ a, P.IsRoot a → ‖a‖ ≤ R) (j k : ℕ) :
    ‖(X ^ j %ₘ P).coeff k‖ ≤ 2 ^ P.natDegree * (j + 1 : ℝ) ^ P.natDegree * R ^ j := by
  generalize hd : P.natDegree = d
  induction d generalizing P j k with
  | zero =>
    have h : P = 1 := by
      rw [eq_C_of_natDegree_eq_zero hd, ← hd, hp.coeff_natDegree, map_one]
    rw [h, modByMonic_one, coeff_zero, norm_zero]
    have : 0 < R := by linarith
    positivity
  | succ d ih =>
    have pd : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (by omega)
    obtain ⟨a, ha⟩ := Complex.exists_root pd
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr ha
    have hq : Q.Monic := by
      rw [hQ, Monic, leadingCoeff_mul, (monic_X_sub_C a).leadingCoeff, one_mul] at hp
      exact hp
    have qd : Q.natDegree = d := by
      rw [hQ, (monic_X_sub_C a).natDegree_mul hq, natDegree_X_sub_C] at hd
      omega
    have qr (b) (hb : Q.IsRoot b) : ‖b‖ ≤ R :=
      hr b (by rw [hQ, IsRoot, eval_mul, hb, mul_zero])
    induction j generalizing k with
    | zero =>
      rw [pow_zero, (modByMonic_eq_self_iff hp).mpr (by rwa [degree_one]), coeff_one,
        Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one, mul_one]
      split
      · rw [norm_one]; exact one_le_pow₀ (by norm_num)
      · rw [norm_zero]; positivity
    | succ j step =>
      rw [recurse hQ hq, Nat.cast_succ]
      exact coeff_step hR (hr a ha) step (fun t => ih hq qr j t qd) k

/-! ## Cut and count -/

include c in
lemma slope_eq : slope E K R = Real.log R / Real.log c.base := by
  have h := congrArg Real.log c.base_pow_degree
  rw [Real.log_pow, Real.log_pow] at h
  have hb := Real.log_pos c.one_lt_base
  have hp : 0 < Real.log ((resChar K).val : ℝ) := Real.log_pos (by
    exact_mod_cast (resChar K).property.one_lt)
  have hk : (0 : ℝ) < absDegree K := by exact_mod_cast absDegree_pos K
  rw [slope, Real.logb]
  field_simp
  linear_combination (Real.log R) * h

lemma scale (hR : 1 ≤ R) {P : Polynomial (integers K)} {b d j}
    (h : TestCut (E := E) P R b d j) :
    R ^ j * c.base ^ b ≤ R ^ P.natDegree * c.base ^ d := by
  rcases h with ⟨rfl, rfl⟩ | rfl
  · exact le_rfl
  have hr : 0 < R := by linarith
  have hb := c.base_pos
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hR))
  rw [add_comm b, pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [← div_le_iff₀ (Real.log_pos c.one_lt_base), mul_div_assoc, ← slope_eq]
  rw [mul_comm]
  exact Nat.le_ceil _

variable {P : Polynomial (𝓞 E)} {m b : ℕ}

private def mainSum (P : Polynomial (𝓞 E)) (j : ℕ)
    (x : Fin m → Word K b) : 𝓞 E :=
  ∑ i : Fin m, (X ^ j %ₘ P).coeff i.val * c.τ (x i)

private def trim (d : ℕ) (x : 𝓞 E) : 𝓞 E := x - c.τ (c.red d x)

private lemma test_eq (hp : P.Monic) (n d j) (x : Fin (P.map c.int).natDegree → Word K b) :
    test c (P.map c.int) n b d j x = c.red n (trim c d (mainSum c P j x)) := by
  rw [test, trim, map_sub]
  have h : (X ^ j %ₘ P).map c.int = X ^ j %ₘ P.map c.int := by
    rw [map_modByMonic _ hp, Polynomial.map_pow, map_X]
  have hh : c.int (mainSum c P j x) =
      ∑ i, (X ^ j %ₘ P.map c.int).coeff i.val * c.int (c.τ (x i)) := by
    simp only [mainSum, ← h, coeff_map, map_sum, map_mul]
  rw [← hh]
  rfl

def InDisk (P : Polynomial (𝓞 E)) (R : ℝ) : Prop :=
  ∀ (σ : E →+* ℂ) (a : ℂ), (P.map (σ.comp (algebraMap (𝓞 E) E))).IsRoot a → ‖a‖ ≤ R

private lemma house_main (hR : 1 ≤ R) (hp : P.Monic) (hr : InDisk P R)
    (j : ℕ) (x : Fin m → Word K b) :
    house (mainSum c P j x : E) ≤
      m * ((2 ^ P.natDegree * (j + 1 : ℝ) ^ P.natDegree * R ^ j) * (c.C * c.base ^ b)) := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro σ
  let t := σ.comp (algebraMap (𝓞 E) E)
  change ‖t (mainSum ..)‖ ≤ _
  rw [mainSum, map_sum]
  refine (norm_sum_le ..).trans ?_
  conv_rhs => rw [← Fintype.card_fin m, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := coeff_bound hR (hp.map t) (hr σ) j i.val
  rw [hp.natDegree_map] at h
  rw [map_mul, norm_mul, ← coeff_map, map_modByMonic _ hp, Polynomial.map_pow, map_X]
  exact mul_le_mul h (c.norm_τ_le _ σ) (norm_nonneg _) ((norm_nonneg _).trans h)

theorem counts_of_disk (hR : 1 ≤ R) (hp : P.Monic) (hr : InDisk P R) :
    Counts c (P.map c.int) R := by
  let m := (P.map c.int).natDegree
  have hm : m = P.natDegree := hp.natDegree_map _
  have hc := c.C_pos
  have hb := c.base_pos
  have hR' : 0 < R := by linarith
  let A := m * 2 ^ m * c.C * R ^ m + c.C
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(2 * A + 1) ^ finrank ℚ E, by positivity, m * finrank ℚ E, ?_⟩
  intro n b d j cut
  have J : 1 ≤ (j + 1 : ℝ) ^ m := one_le_pow₀ (by simp)
  let S : Set (𝓞 E) := Set.range (fun x : Fin m → Word K b => trim c d (mainSum c P j x))
  have strong : ∀ a ∈ S, c.red d a = 0 ∧ house (a : E) ≤ A * (j + 1 : ℝ) ^ m * c.base ^ d := by
    rintro _ ⟨x, rfl⟩
    refine ⟨by simp [trim], ?_⟩
    dsimp only
    rw [trim]
    refine (House.house_sub_le ..).trans ?_
    unfold A
    rw [add_mul, add_mul]
    refine add_le_add ?_ ((c.house_τ _).trans <|
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le J) (by positivity))
    refine (house_main c hR hp hr j x).trans ?_
    rw [← hm]
    calc
      _ = m * 2 ^ m * c.C * (j + 1 : ℝ) ^ m * (R ^ j * c.base ^ b) := by ring
      _ ≤ m * 2 ^ m * c.C * (j + 1 : ℝ) ^ m * (R ^ m * c.base ^ d) :=
        mul_le_mul_of_nonneg_left (scale c hR cut) (by positivity)
      _ = _ := by ring
  obtain ⟨hs, size⟩ := c.packing (by positivity) 0 strong
  have sub : Set.range (test c (P.map c.int) n b d j) ⊆ c.red n '' S := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, (test_eq c hp n d j x).symm⟩
  have ht := (Set.ncard_le_ncard sub (hs.image _)).trans (Set.ncard_image_le hs)
  refine ((Nat.cast_le (α := ℝ)).mpr ht).trans (size.trans ?_)
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  conv_rhs => rw [add_mul, one_mul, mul_assoc]
  gcongr

open Filter
open scoped Topology

variable {c} {P₀ : Polynomial (integers K)}

theorem Counts.limit (h : Counts c P₀ R) (b d j : ℕ → ℕ)
    (cut : ∀ n, TestCut (E := E) P₀ R (b n) (d n) (j n))
    {B : ℝ} (hB : 0 < B) (hj : ∀ᶠ n in atTop, j n + 1 ≤ B * (n : ℝ)) :
    Tendsto (fun n => Real.log (count c P₀ n (b n) (d n) (j n)) / n) atTop (𝓝 0) := by
  obtain ⟨A, hA, k, bound⟩ := h
  have tend : Tendsto
      (fun n : ℕ => Real.log (A * B ^ k) / n + k * (Real.log n / n)) atTop (𝓝 0) := by
    have x : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds.div_atTop
      (a := Real.log (A * B ^ k)) tendsto_natCast_atTop_atTop).add (x.const_mul (k : ℝ))
  have hc (n : ℕ) : 1 ≤ (count c P₀ n (b n) (d n) (j n) : ℝ) := by
    norm_cast
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tend ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (Real.log_nonneg (hc n)) (by positivity)
  · filter_upwards [hj, eventually_gt_atTop 0] with n jn hn
    rw [← mul_div_assoc, ← add_div, ← Real.log_pow, ← Real.log_mul
      (by positivity) (by positivity), mul_assoc, ← mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.log_le_log (zero_lt_one.trans_le (hc n))
    refine (bound n _ _ _ (cut n)).trans ?_
    gcongr

theorem Counts.fixed (h : Counts c P₀ R) (b : ℕ → ℕ) :
    Tendsto (fun n => Real.log (count c P₀ n (b n) (b n) P₀.natDegree) / n)
      atTop (𝓝 0) := by
  refine h.limit b b (fun _ => P₀.natDegree) (fun _ => .inl ⟨rfl, rfl⟩) one_pos ?_
  filter_upwards [eventually_ge_atTop (P₀.natDegree + 1)] with n hn
  simpa only [one_mul] using (show (P₀.natDegree : ℝ) + 1 ≤ n by exact_mod_cast hn)

theorem Counts.linear (h : Counts c P₀ R) (b : ℕ → ℕ) {s : ℝ} (hs : 0 ≤ s) :
    let j := fun n : ℕ => ⌊s * n⌋₊
    let d := fun n => b n + ⌈slope E K R * j n⌉₊
    Tendsto (fun n => Real.log (count c P₀ n (b n) (d n) (j n)) / n)
      atTop (𝓝 0) := by
  intro j d
  refine h.limit b d j (fun _ => .inr rfl) (B := s + 1) (by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [add_mul, one_mul]
  exact add_le_add (Nat.floor_le (by positivity)) (by exact_mod_cast hn)

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

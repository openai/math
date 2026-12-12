module

public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.HurwitzSpec
public import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
public import OAI.NumberTheory.Transcendence.MixedTate.OverOne
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Proof
import OAI.NumberTheory.Transcendence.Shared.TatePi
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! # Free generators for Hurwitz algebras

Given independence over F₁, this follows by character orthogonality,
the standard special-value formulas of critical parity, and primitivation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open HurwitzZeta ZMod DirichletCharacter

namespace HurwitzPair

variable (p : HurwitzPair)

local instance : NeZero p.q := ⟨Nat.ne_zero_of_lt p.hq⟩

/-- Characters of noncritical parity (not necessarily primitive). -/
abbrev Proper := {χ : DirichletCharacter ℂ p.q // χ (-1) = (-1) ^ (p.n-1)}

variable {N M : ℕ}

theorem parity_raise (χ : DirichletCharacter ℂ N) (h : N ∣ M) :
    changeLevel h χ (-1) = χ (-1) := by
  have e := changeLevel_eq_cast_of_dvd χ h (-1)
  rwa [Units.val_neg, Units.val_one, cast_neg h, cast_one h] at e

def raise (i : p.gen) : p.Proper :=
  ⟨changeLevel i.2.2 i.1.χ, by rw [parity_raise, i.1.parity, i.2.1]⟩

theorem raise_bijective : Function.Bijective p.raise := by
  constructor
  · rintro ⟨i,ei,di⟩ ⟨j,ej,dj⟩ h
    apply Subtype.ext
    have h' : changeLevel di i.χ = changeLevel dj j.χ := congrArg Subtype.val h
    have cn := congrArg conductor h'
    rw [conductor_changeLevel, conductor_changeLevel, i.prim, j.prim] at cn
    rcases i with ⟨m,N,_,_,_,_⟩
    rcases j with ⟨n,M,_,_,_,_⟩
    dsimp only at ei ej cn
    subst m n N
    cases changeLevel_injective _ h'
    rfl
  · rintro ⟨χ,hχ⟩
    exact ⟨⟨⟨p.n,χ.conductor,χ.primitiveCharacter,p.hn,Nat.pos_of_ne_zero χ.conductor_ne_zero,
      χ.primitiveCharacter_isPrimitive, by
        rw [← parity_raise _ χ.conductor_dvd_level, changeLevel_primitiveCharacter, hχ]⟩,
      rfl,χ.conductor_dvd_level⟩, Subtype.ext χ.changeLevel_primitiveCharacter⟩

def sign : ℂ := (-1) ^ (p.n - 1)

theorem sign_sq : p.sign ^ 2 = 1 := by rw [sign, pow_right_comm]; simp

lemma split (χ : DirichletCharacter ℂ p.q) :
    χ (-1) = p.sign ∨ χ (-1) = -p.sign :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sign_sq, ← map_pow]; simp)

lemma card : p.gen.Finite ∧ p.gen.ncard = p.q.totient / 2 := by
  classical
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective _ p.raise_bijective.1), ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective _ p.raise_bijective)]
  have h : (2 : ℂ) * Nat.card p.Proper = p.q.totient := by
    have hm : (-1 : ZMod p.q) ≠ 1 := by
      intro e
      have ht : ((2 : ℕ) : ZMod p.q) = 0 := by rw [Nat.cast_ofNat, ← one_add_one_eq_two, ← neg_add_cancel 1, e]
      exact p.hq.not_ge (Nat.le_of_dvd (by decide) ((natCast_eq_zero_iff ..).mp ht))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole, Finset.mul_sum]
    calc
      _ = ∑ χ : DirichletCharacter ℂ p.q, (1 + p.sign * χ (-1)) := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        split_ifs with hx
        · rw [show _ = p.sign from hx, ← sq, sign_sq]; norm_num
        · rw [(p.split χ).resolve_left hx, mul_neg, ← sq, sign_sq]; norm_num
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_characters_eq_zero _ hm, mul_zero,
          add_zero, Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card,
          card_eq_totient_of_hasEnoughRootsOfUnity]
  norm_cast at h
  omega

section critical

open Complex

variable {K : IntermediateField qbar ℂ}

lemma critical_exp (hπ : (Real.pi : ℂ) ∈ K)
    {n : ℕ} (hn : 2 ≤ n) [NeZero N] (a : ZMod N) :
    expZeta (toAddCircle a) n + (-1 : ℂ)^n * expZeta (-toAddCircle a) n ∈ K := by
  have h2 : (2 : ℂ) ∈ K := by simp
  let x : ℝ := a.val / N
  have hx : x ∈ Set.Icc 0 1 :=
    ⟨by unfold x; positivity, (div_le_one (by exact_mod_cast NeZero.pos _)).mpr (by exact_mod_cast a.val_lt.le)⟩
  rw [toAddCircle_apply]
  have h (k m : ℕ) : (-1 : ℂ)^k * (2 * (Real.pi : ℂ))^m / 2 / m.factorial *
      Polynomial.eval (x : ℂ) ((Polynomial.bernoulli m).map (algebraMap ℚ ℂ)) ∈ K := by
    rw [show (x : ℂ) = algebraMap ℚ ℂ (a.val / N) by simp only [x, ofReal_div, ofReal_natCast, map_div₀, map_natCast], Polynomial.eval_map_apply]
    exact K.mul_mem (K.div_mem (K.div_mem (K.mul_mem (pow_mem (K.neg_mem K.one_mem) k)
      (pow_mem (K.mul_mem h2 hπ) m)) (by simp)) (K.natCast_mem _)) (by simp)
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [show n = 2*k by omega, pow_mul, show (-1:ℂ)^2 = 1 by norm_num, one_pow, one_mul]
    have hc : cosZeta x (2*k) ∈ K := (cosZeta_two_mul_nat (k := k) (by omega) hx).symm ▸ h _ _
    rw [cosZeta_eq] at hc
    push_cast
    simpa only [div_mul_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)] using K.mul_mem hc h2
  · rw [hk, pow_succ, pow_mul, show (-1:ℂ)^2 = 1 by norm_num, one_pow, one_mul, neg_one_mul, ← sub_eq_add_neg]
    have hs : sinZeta x (2*k+1) ∈ K := (sinZeta_two_mul_nat_add_one (k := k) (by omega) hx).symm ▸ h _ _
    rw [sinZeta_eq] at hs
    push_cast
    simpa only [div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) I_ne_zero)] using
      K.mul_mem hs (K.mul_mem h2 (I_mem_field K))

public theorem critical_L (hπ : (Real.pi : ℂ) ∈ K)
    {n : ℕ} (hn : 2 ≤ n) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ (-1) = (-1 : ℂ)^n) :
    LSeries (fun m => χ m) n ∈ K := by
  let A := 𝓕⁻ χ
  have e : 𝓕 A = χ := dft.apply_symm_apply _
  have f (a) : A (-a) = χ (-1) * A a := by
    refine congrFun (show (fun j => A (-j)) = χ (-1) • A from ?_) a
    apply dft.injective
    rw [dft_comp_neg, _root_.map_smul, e]
    ext j : 1
    rw [Pi.smul_apply, smul_eq_mul, ← map_mul, neg_one_mul]
  have hR : 1 < (n : ℂ).re := by rw [natCast_re]; exact_mod_cast hn
  have h1 : (n : ℂ) ≠ 1 := fun e => by simp [e] at hR
  rw [← LFunction_eq_LSeries _ hR, ← e, LFunction_dft A (Or.inr h1)]
  suffices h : 2 * ∑ j, A j * expZeta (toAddCircle (-j)) n ∈ K by
    simpa using K.mul_mem (K.inv_mem (by simp : (2 : ℂ) ∈ K)) h
  rw [two_mul]
  nth_rw 2 [← Equiv.sum_comp (Equiv.neg _)]
  rw [← Finset.sum_add_distrib]
  refine sum_mem (fun j _ => ?_)
  have hA : A j ∈ qbar := by
    dsimp only [A]
    rw [invDFT_apply]
    refine qbar.mul_mem (qbar.inv_mem (qbar.natCast_mem _))
      (sum_mem fun i _ => qbar.mul_mem ?_ (DLIndex.dir_mem _ _))
    apply IsIntegral.of_pow (NeZero.pos N)
    rw [← AddChar.map_nsmul_eq_pow]
    simp [isIntegral_one]
  rw [Equiv.neg_apply, f, mul_comm (χ _), mul_assoc, ← mul_add, hχ,
    map_neg _ (-j)]
  exact K.mul_mem (K.algebraMap_mem ⟨_,hA⟩) (critical_exp hπ hn _)

end critical

section

variable {K : IntermediateField qbar ℂ} (R : Subalgebra K ℂ)

lemma mem_q {z : ℂ} (h : z ∈ qbar) : z ∈ R :=
  R.algebraMap_mem ⟨_,K.algebraMap_mem ⟨_,h⟩⟩

lemma scalar {c z : ℂ} (hc : c ∈ qbar) (hne : c ≠ 0) :
    c * z ∈ R ↔ z ∈ R :=
  ⟨fun h => by simpa [hne] using R.mul_mem (mem_q R (qbar.inv_mem hc)) h,
   R.mul_mem (mem_q R hc)⟩

lemma one_lt : 1 < (p.n : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast p.hn

def L (χ : DirichletCharacter ℂ p.q) : ℂ := LSeries (fun m => χ m) p.n

def zeta (a : ZMod p.q) : ℂ := hurwitzZeta (toAddCircle a) p.n

lemma L_mem (χ : DirichletCharacter ℂ p.q) :
    p.L χ ∈ R ↔ ∑ a, χ a * p.zeta a ∈ R := by
  rw [L, ← LFunction_eq_LSeries _ p.one_lt, LFunction, Complex.cpow_neg, Complex.cpow_natCast]
  exact scalar R (qbar.inv_mem (pow_mem (qbar.natCast_mem _) _)) (by simp [NeZero.ne p.q])

lemma values_ZMod : p.values ⊆ R ↔ ∀ a : ZMod p.q, IsUnit a → p.zeta a ∈ R := by
  have : Fact (1 < p.q) := ⟨Nat.lt_of_succ_lt p.hq⟩
  constructor
  · intro h a ha
    rw [zeta,toAddCircle_apply]
    apply h
    exact ⟨a.val,val_pos.mpr ha.ne_zero,a.val_lt,
      (isUnit_iff_coprime ..).mp (by simpa),rfl⟩
  · rintro h _ ⟨a,-,-,hc,rfl⟩
    have := h a ((isUnit_iff_coprime ..).mpr hc)
    rwa [zeta,toAddCircle_natCast] at this

lemma values_iff_L : p.values ⊆ R ↔ ∀ χ, p.L χ ∈ R := by
  rw [values_ZMod]
  simp_rw [L_mem]
  constructor
  · intro h χ
    refine sum_mem fun a _ => ?_
    by_cases u : IsUnit a
    · exact R.mul_mem (mem_q R (DLIndex.dir_mem _ _)) (h a u)
    · rw [χ.map_nonunit u, zero_mul]
      exact R.zero_mem
  · intro h a ha
    have hs : ∑ χ : DirichletCharacter ℂ p.q,
        χ a⁻¹ * ∑ b, χ b * p.zeta b ∈ R :=
      sum_mem fun χ _ => R.mul_mem (mem_q R (DLIndex.dir_mem _ _)) (h χ)
    simp_rw [Finset.mul_sum, ← mul_assoc] at hs
    rw [Finset.sum_comm] at hs
    simp_rw [← Finset.sum_mul, sum_char_inv_mul_char_eq ℂ ha] at hs
    have hφ : p.q.totient ≠ 0 := Nat.ne_of_gt (Nat.totient_pos.mpr (NeZero.pos _))
    apply (scalar R (qbar.natCast_mem p.q.totient) (Nat.cast_ne_zero.mpr hφ)).mp
    simpa [ite_mul] using hs

lemma gen_mem (i : p.gen) :
    i.1.val ∈ R ↔ p.L (p.raise i).1 ∈ R := by
  have nz := LSeries_ne_zero_of_one_lt_re (changeLevel i.2.2 i.1.χ) p.one_lt
  rw [LSeries_changeLevel _ _ p.one_lt] at nz
  change _ ↔ p.L (changeLevel i.2.2 i.1.χ) ∈ R
  conv_lhs => rw [DLIndex.val,i.2.1]
  rw [L,LSeries_changeLevel _ _ p.one_lt,mul_comm]
  refine (scalar R ?_ (mul_ne_zero_iff.mp nz).2).symm
  refine prod_mem fun m _ => qbar.sub_mem qbar.one_mem
    (qbar.mul_mem (DLIndex.dir_mem _ _) ?_)
  rw [Complex.cpow_neg, Complex.cpow_natCast]
  exact qbar.inv_mem (pow_mem (qbar.natCast_mem _) _)

lemma values_iff_gen (hπ : (Real.pi : ℂ) ∈ K) :
    p.values ⊆ R ↔ DLIndex.val '' p.gen ⊆ R := by
  rw [values_iff_L]
  constructor
  · rintro h _ ⟨i,hi,rfl⟩
    exact (p.gen_mem R ⟨i,hi⟩).mpr (h _)
  · intro h χ
    rcases p.split χ with e|e
    · obtain ⟨i,hi⟩ := p.raise_bijective.2 ⟨χ,e⟩
      have := (p.gen_mem R i).mp (h ⟨_,i.2,rfl⟩)
      rw [hi] at this
      exact this
    · refine R.algebraMap_mem ⟨_, critical_L hπ p.hn χ ?_⟩
      rw [e, ← neg_one_mul, sign, ← pow_succ', Nat.sub_add_cancel (Nat.le_of_lt p.hn)]

end
end HurwitzPair

public theorem HurwitzValues.assemblyStep [OneKummerTheory] (h : DirichletOverOne) :
    HurwitzValues where
  free := DirichletOver.all h
  card := HurwitzPair.card
  series p a _ ha := by
    have pos : (0:ℝ) < p.q := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) p.hq.le
    have hx : (a : ℝ) / p.q ∈ Set.Icc 0 1 :=
      ⟨by positivity, (div_le_one pos).mpr (by exact_mod_cast ha.le)⟩
    simpa only [HurwitzPair.value, zpow_neg, zpow_natCast, Complex.cpow_natCast,
      Complex.ofReal_div, Complex.ofReal_natCast, one_div] using
      hasSum_hurwitzZeta_of_one_lt_re hx p.one_lt
  eq S := by
    have hπ : (Real.pi : ℂ) ∈ F1 :=
      (tatePeriod_mem_iff_pi _).mp (logField_le_F1 (mem_logField (by simp)))
    apply eq_of_forall_ge_iff
    intro R
    simp_rw [Algebra.adjoin_le_iff, Set.image_iUnion, Set.iUnion_subset_iff,
      HurwitzPair.values_iff_gen _ R hπ]

end OAI.NumberTheory.Transcendence.MixedTate

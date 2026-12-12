module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.Tangent
import Mathlib.Tactic.Module

/-!
# Tangent Hodge star and positivity

Use the star S = C⁻¹ W built from the triple's Weyl element and the
Weil operator. This differs by degree signs from the usual star, so
the positive pairing uses reversal on the other side.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open Module Ext
open scoped ComplexConjugate ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F]


/-! ### Star -/

open Classical in
def hstar (ω : Ext E) : Ext E ≃ₗ[ℂ] Ext E :=
  if h : Positive ω then h.triple.weyl ≪≫ₗ weil.symm.toLinearEquiv
  else .refl _ _

variable {ω : Ext E} {x : Ext E} {k : ℤ}

namespace Positive
variable (h : Positive ω)
include h

lemma hstar_eq (x : Ext E) : hstar ω x = weil.symm (h.triple.weyl x) := by
  rw [hstar, dite_eq_left h]
  rfl

lemma hstar_deg (hx : HasDeg x k) : HasDeg (hstar ω x) ((finrank ℝ E : ℤ)-k) := by
  rw [h.hstar_eq, weil_symm_def]
  refine (hasDeg_of_extWeight ?_).pull _
  refine (h.triple.h_weyl_of (extWeight_eq hx)).trans ?_
  congr 1
  rw [real_dim]
  push_cast
  ring

lemma hstar_one : hstar ω 1 = ((finrank ℂ E).factorial : ℂ)⁻¹ • ω ^ (finrank ℂ E) := by
  let d := finrank ℂ E
  have h₁ : h.triple.h 1 = (-(d:ℂ)) • (1 : Ext E) :=
    (extWeight_eq hasDeg_one).trans (by simp [d])
  have he : (h.triple.e ^ d) 1 = ω ^ d := by
    change (Algebra.lmul ℂ _ ω ^ d) _ = _
    rw [← map_pow]
    exact mul_one _
  rw [h.hstar_eq, h.triple.weyl_of_lowest h₁ (lower_one ω), he]
  rw [AlgEquiv.symm_apply_eq, map_smul, map_pow, h.weil_eq]

lemma pow_ne_zero : ω ^ (finrank ℂ E) ≠ 0 := by
  intro h0
  apply one_ne_zero (α := Ext E)
  apply (hstar ω).injective
  rw [h.hstar_one, h0, smul_zero, map_zero]

lemma hstar_contract (v : E) (x : Ext E) :
    hstar ω (contract v x) = ι (flat ω v) * hstar ω x := by
  let A : End ℂ (Ext E) := contract v
  let ℓ := ι (flat ω (J v))
  have hw : h.triple.adjoint.h A = (-((1:ℕ):ℂ)) • A :=
    (extWeight_lie A (-1) (fun _ _ hx => hx.contract _)).trans (by norm_num)
  have he (y : Ext E) : h.triple.adjoint.e A y = -ℓ * y := by
    change ω * contract v y - contract v (ω * y) = _
    rw [h.contract_mul, neg_mul, sub_add_cancel_right]
  have h0 : (h.triple.adjoint.e ^ (1+1)) A = 0 := by
    rw [sq, End.mul_apply]
    ext y
    change ω * h.triple.adjoint.e A y - h.triple.adjoint.e A (ω * y) = 0
    have hc := h.deg.comm_right (-ℓ)
    norm_num at hc
    rw [he, he, ← mul_assoc, mul_neg, hc, ← neg_mul, mul_assoc, sub_self]
  have hw' : h.triple.adjoint.weyl A = h.triple.adjoint.e A := by
    simpa using h.triple.adjoint.weyl_of_primitive hw h0
  rw [h.hstar_eq, h.hstar_eq, AlgEquiv.symm_apply_eq, map_mul, h.weil_flat,
    AlgEquiv.apply_symm_apply]
  change h.triple.weyl (A x) = _
  rw [h.triple.weyl_adjoint, hw', he]

end Positive

/-! ### Reversal -/

@[expose] def revCoeff (k : ℤ) : ℂ := (-1) ^ (k * (k-1) / 2)

lemma revCoeff_step (k : ℤ) :
    revCoeff (k+1) = revCoeff k * (-1) ^ k := by
  unfold revCoeff
  rw [← zpow_add₀ (by norm_num)]
  congr 1
  have : (k+1)*(k+1-1) = k*(k-1) + k*2 := by ring
  omega

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
section

def rev : End ℂ (Ext E) :=
  ∑ k ∈ Finset.Icc 0 (finrank ℝ E : ℤ), revCoeff k • proj k

lemma rev_eq (hx : HasDeg x k) : rev x = revCoeff k • x := by
  by_cases he : x = 0
  · simp [he]
  rw [rev, LinearMap.sum_apply, Finset.sum_eq_single_of_mem k (Finset.mem_Icc.mpr (hx.bounds he))]
  · rw [LinearMap.smul_apply, hx.proj_self]
  · intro i _ hi; rw [LinearMap.smul_apply, hx.proj_eq, ite_eq_right hi, smul_zero]

lemma rev_deg (hx : HasDeg x k) : HasDeg (rev x) k := by rw [rev_eq hx]; exact hx.smul _

lemma rev_one : rev (1 : Ext E) = 1 := by rw [rev_eq hasDeg_one]; simp [revCoeff]

lemma rev_pull (g : E →L[ℝ] F) (x : Ext F) :
    rev (pull g x) = pull g (rev x) := by
  induction x using homogeneous_induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | hom n x hx => rw [rev_eq (hx.pull g), rev_eq hx, map_smul]

lemma rev_ι_mul (ℓ : Cov E) (x : Ext E) :
    rev (ι ℓ * x) = rev x * ι ℓ := by
  induction x using homogeneous_induction with
  | add x y hx hy => rw [mul_add, map_add, map_add, add_mul, hx, hy]
  | hom n x hx =>
    rw [rev_eq ((hasDeg_ι ℓ).mul hx), rev_eq hx, smul_mul_assoc, Ext.mul_ι,
      hx.sign_eq, mul_smul_comm, smul_smul, add_comm 1 n, revCoeff_step]

end

/-! ### Positivity -/

section

variable {m : ℕ} (ω : Ext E) (b : Fin m → E)

def density : Ext E →ₗ⋆[ℂ] Ext E →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => eval b (rev (bar x) * hstar ω y)
      map_add' := by simp [mul_add]
      map_smul' := by simp }
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp

lemma density_def (x y : Ext E) :
    density ω b x y = eval b (rev (bar x) * hstar ω y) := by rfl

variable {ω b} (h : Positive ω)
include h

private lemma density_ι_mul (v : E) (x y : Ext E) :
    density ω b (ι (flat ω v) * x) y = density ω b x (contract v y) := by
  rw [density_def, density_def, map_mul bar, h.bar_flat, rev_ι_mul, mul_assoc, h.hstar_contract]

private lemma density_proj (hm : finrank ℝ E = m)
    (hx : HasDeg x k) (y : Ext E) : density ω b x y = density ω b x (proj k y) := by
  induction y using homogeneous_induction with
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | hom n y hy =>
    rw [hy.proj_eq]
    split
    · rfl
    · rw [map_zero, density_def]
      exact ((rev_deg hx.bar).mul (h.hstar_deg hy)).eval_eq_zero _ (by omega)

variable (hb : 0 < eval b (ω ^ (finrank ℂ E)))
include hb

private lemma density_one_pos : 0 < density ω b 1 1 := by
  rw [density_def, map_one, rev_one, one_mul, h.hstar_one, map_smul, smul_eq_mul]
  exact mul_pos (by positivity) hb

private lemma density_deg_zero_pos (hx : HasDeg x 0) (hne : x ≠ 0) :
    0 < density ω b x x := by
  have he := hx.algebraMap_aug
  have hn : aug x ≠ 0 := fun he' => hne (he.symm.trans (by rw [he', map_zero]))
  rw [← he, Algebra.algebraMap_eq_smul_one, map_smulₛₗ (density ω b), LinearMap.smul_apply,
    map_smul, smul_smul, smul_eq_mul]
  exact mul_pos (star_mul_self_pos (isUnit_iff_ne_zero.mpr hn).isRegular) (density_one_pos h hb)

private lemma density_deg_pos (hx : HasDeg x k) (hne : x ≠ 0) :
    0 < density ω b x x := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (hx.bounds hne).1
  induction n generalizing x with
  | zero => exact density_deg_zero_pos h hb hx hne
  | succ n ih =>
    obtain ⟨u,hu⟩ := h.exists_frame
    let k := (n.succ : ℤ)
    have hk : 0 < (k:ℂ) := by exact_mod_cast (show 0 < k by omega)
    have he := hu.euler h hx
    have hd (v : E) : HasDeg (contract v x) n := by simpa using hx.contract v
    refine pos_of_mul_pos_right (a := (k:ℂ)) ?_ hk.le
    have he' : (k:ℂ) * density ω b x x = density ω b ((k:ℂ) • x) x := by simp
    rw [he', ← he, map_sum, LinearMap.sum_apply]
    simp only [density_ι_mul h]
    apply Finset.sum_pos'
    · intro i _
      by_cases hz : contract (u i) x = 0
      · rw [hz, map_zero]
      · exact (ih hz (hd _)).le
    · have hn : ∃ i, contract (u i) x ≠ 0 := by
        by_contra! hz
        exact smul_ne_zero hk.ne' hne (he.symm.trans (by simp [hz]))
      obtain ⟨i,hi⟩ := hn
      exact ⟨i, Finset.mem_univ _, ih hi (hd _)⟩

lemma Positive.density_pos (hm : finrank ℝ E = m) (hx : x ≠ 0) :
    0 < eval b (rev (bar x) * hstar ω x) := by
  rw [← density_def]
  nth_rw 1 [← sum_proj x]
  rw [map_sum, LinearMap.sum_apply]
  apply Finset.sum_pos'
  · intro k _
    rw [density_proj h hm (hasDeg_proj _ _)]
    by_cases hz : proj k x = 0
    · rw [hz, map_zero]
    · exact (density_deg_pos h hb (hasDeg_proj _ _) hz).le
  · have hn : ∃ k, proj k x ≠ 0 := by
      by_contra! hz
      exact hx (ext_proj (by simp [hz]))
    obtain ⟨k,hk⟩ := hn
    refine ⟨k, Finset.mem_Icc.mpr ((hasDeg_proj _ _).bounds hk), ?_⟩
    rw [density_proj h hm (hasDeg_proj _ _)]
    exact density_deg_pos h hb (hasDeg_proj _ _) hk

end

/-! ### Symbol of d − S⁻¹ d S -/

open Complex (I)

def diracSymbol (ω : Ext E) (ξ : E →L[ℝ] ℝ) : End ℂ (Ext E) where
  toFun x := I • (ι (Complex.ofRealCLM.comp ξ) * x -
    (hstar ω).symm (ι (Complex.ofRealCLM.comp ξ) * hstar ω x))
  map_add' _ _ := by simp [mul_add, add_sub_add_comm, smul_add]
  map_smul' _ _ := by
    rw [map_smul, mul_smul_comm, mul_smul_comm, map_smul, ← smul_sub, smul_comm, RingHom.id_apply]

lemma diracSymbol_def (ω : Ext E) (ξ : E →L[ℝ] ℝ) (x : Ext E) :
    diracSymbol ω ξ x = I • (ι (Complex.ofRealCLM.comp ξ) * x -
      (hstar ω).symm (ι (Complex.ofRealCLM.comp ξ) * hstar ω x)) := by rfl

lemma diracSymbol_smul (ω : Ext E) (c : ℝ) (ξ : E →L[ℝ] ℝ) :
    diracSymbol ω (c • ξ) = (c:ℂ) • diracSymbol ω ξ := by
  ext x
  rw [LinearMap.smul_apply, diracSymbol_def, diracSymbol_def,
    show Complex.ofRealCLM.comp (c • ξ) = (c:ℂ) • Complex.ofRealCLM.comp ξ by ext; simp,
    map_smul, smul_mul_assoc, smul_mul_assoc, map_smul, ← smul_sub, smul_comm]

lemma Positive.elliptic (h : Positive ω) (ξ : E →L[ℝ] ℝ) (r : ℝ)
    (hne : (ξ,r) ≠ 0) (hx : diracSymbol ω ξ x + (I * r) • x = 0) : x = 0 := by
  obtain ⟨v,hv⟩ := h.exists_flat ξ
  have hσ (y : Ext E) :
      diracSymbol ω ξ y = I • (ι (flat ω v) * y - contract v y) := by
    rw [diracSymbol_def, ← hv, ← h.hstar_contract, LinearEquiv.symm_apply_apply]
  have hsq : diracSymbol ω ξ (diracSymbol ω ξ x) = flat ω v v • x := by
    rw [hσ x, map_smul, hσ, smul_smul, Complex.I_mul_I, neg_one_smul, mul_sub,
      ← mul_assoc, ι_sq, map_sub, contract_contract, contract_ι_mul, zero_mul]
    abel
  have hp : 0 < flat ω v v + (r:ℂ)^2 := by
    rw [← Complex.ofReal_pow]
    by_cases hz : v = 0
    · have hz' : ξ = 0 := by
        ext w
        have he := DFunLike.congr_fun hv w
        simpa [hz] using he.symm
      have hr : r ≠ 0 := fun hr => hne (by rw [hz', hr]; rfl)
      rw [hz, map_zero, zero_add]
      exact_mod_cast sq_pos_of_ne_zero hr
    · exact add_pos_of_pos_of_nonneg (h.flat_pos v hz) (by positivity)
  refine (smul_eq_zero.mp (?_ : (flat ω v v + (r:ℂ)^2) • x = 0)).resolve_left hp.ne'
  rw [add_eq_zero_iff_eq_neg, ← neg_smul] at hx
  rw [add_smul, ← hsq, hx, map_smul, hx, smul_smul, ← sq, neg_sq, mul_pow,
    Complex.I_sq, neg_one_mul, neg_smul, neg_add_cancel]


/-! ### Orientation

Evaluating the volume form ω^d on interleaved tuple v₁, Jv₁, v₂, Jv₂, …
is positive if a basis. For nonnegativity, induct via projection off the
first pair.
-/

@[expose] def Paired {m : ℕ} (b : Fin m → E) : Prop :=
  ∀ i j : Fin m, i.val % 2 = 0 → i.val + 1 = j.val → b j = J (b i)

omit [NormedSpace ℂ E] in
private lemma eval_ι_mul_zero {m : ℕ} (b : Fin m → E)
    (ℓ : Cov E) (h : ∀ i, ℓ (b i) = 0) (x : Ext E) :
    eval b (ι ℓ * x) = 0 := by
  cases m with
  | zero => simp
  | succ m => rw [eval_ι_mul]; simp [h]

omit [NormedSpace ℂ E] in
private lemma eval_congr {m : ℕ} (b c : Fin m → E)
    (hx : ∀ i, contract (b i) x = contract (c i) x) :
    eval b x = eval c x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [eval_succ, hx, eval_succ c]
    apply ih
    intro i
    rw [contract_comm, hx, neg_eq_iff_eq_neg, ← contract_comm]

namespace Positive
variable (h : Positive ω)
include h

private lemma projection (v : E) (hv : v ≠ 0) :
    ∃ p : E → E, (∀ w, p (J w) = J (p w)) ∧ (∀ w, flat ω (J v) (p w) = 0) ∧
      ∀ (x : Ext E) (m : ℕ) (b : Fin m → E),
        eval b (contract (J v) (contract v x)) =
        eval (fun i => p (b i)) (contract (J v) (contract v x)) := by
  let c (u w : E) := (flat ω u w).re / (flat ω v v).re
  have hzero : flat ω (J v) v = 0 := by
    rw [h.flat_J, eval_succ, eval_succ]
    simp
  refine ⟨fun w => w - c v w • v - c (J v) w • J v, ?_, ?_, ?_⟩
  · intro w
    have hc : c v (J w) = -c (J v) w := by
      rw [show c v (J w) = c (J v) (J (J w)) from by simp only [c, h.flat_J_J]]
      simp [c, neg_div]
    have hc' : c (J v) (J w) = c v w := by simp [c, h.flat_J_J]
    beta_reduce
    rw [hc, hc', map_sub, map_sub, map_smul, map_smul, J_J, neg_smul, smul_neg]
    abel
  · intro w
    have hc (u : E) : (c u w : ℂ) = flat ω u w / flat ω v v := by simp [c, h.flat_real]
    rw [map_sub, map_sub, map_smul, map_smul, hzero, smul_zero, sub_zero, h.flat_J_J,
      Complex.real_smul, hc, div_mul_cancel₀ _ (h.flat_pos v hv).ne', sub_self]
  · intro x m b
    apply eval_congr
    intro i
    simp [contract_comm v (J v)]

lemma contract_pow (v : E) (n : ℕ) :
    contract v (ω ^ (n+1)) = (n+1 : ℂ) • (ι (flat ω (J v)) * ω^n) := by
  induction n with
  | zero => simpa using h.contract_eq v
  | succ n ih =>
    rw [pow_succ', h.contract_mul, ih, pow_succ', mul_smul_comm, ← mul_assoc ω,
      Ext.mul_ι, h.sign_eq, mul_assoc]
    push_cast
    module

lemma eval_pow_nonneg (n : ℕ) (b : Fin (2*n) → E) (hb : Paired b) :
    0 ≤ eval b (ω ^ n) := by
  induction n with
  | zero =>
    change Fin 0 → E at b
    simp only [pow_zero]
    exact (eval_zero b 1).symm ▸ (by simp : 0 ≤ aug (1 : Ext E))
  | succ n ih =>
    change Fin (2*n+1+1) → E at b
    let v := b 0
    let c (i : Fin (2*n)) := b i.succ.succ
    rw [eval_succ b, eval_succ, hb 0 _ rfl rfl]
    change 0 ≤ eval c (contract (J v) (contract v _))
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨p,hp,ho,he⟩ := h.projection v hv
    rw [he, h.contract_pow, map_smul, contract_ι_mul, h.flat_J_J, map_smul, map_sub,
      eval_ι_mul_zero _ _ (fun i => ho _), sub_zero, map_smul, smul_eq_mul, smul_eq_mul]
    refine mul_nonneg (by positivity) (mul_nonneg (h.flat_pos v hv).le (ih _ ?_))
    intro i j hi hj
    rw [← hp]
    refine congrArg p (hb i.succ.succ j.succ.succ ?_ ?_)
    · change (i.val+1+1)%2 = 0; omega
    · change i.val+1+1+1 = j.val+1+1; omega

end Positive

omit [NormedSpace ℂ E] in
lemma eval_in_basis {m : ℕ} (b : Basis (Fin m) ℝ E) (c : Fin m → E) (x : Ext E) :
    eval c x = b.det c • eval b x := by
  have test (f : ℂ →ₗ[ℝ] ℝ) : f (eval c x) = f (b.det c • eval b x) := by
    let a := f.compAlternatingMap (toAlt m x)
    rw [map_smul, ← toAlt_apply, ← toAlt_apply]
    change a c = b.det c • a b
    nth_rw 1 [AlternatingMap.eq_smul_basis_det b a]
    rw [AlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  exact Complex.ext (test Complex.reLm) (test Complex.imLm)

lemma Positive.eval_pow_pos (h : Positive ω) {m : ℕ}
    (b : Basis (Fin m) ℝ E) (hb : Paired (E := E) b) :
    0 < eval b (ω ^ (finrank ℂ E)) := by
  have hd := finrank_eq_card_basis b
  rw [real_dim, Fintype.card_fin] at hd
  subst m
  refine (h.eval_pow_nonneg _ _ hb).lt_of_ne (Ne.symm fun hz => h.pow_ne_zero ?_)
  have he : HasDeg (ω ^ (finrank ℂ E)) ((2 * finrank ℂ E : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    exact h.deg.pow _
  refine he.ext_eval (hasDeg_zero _) (fun c => ?_)
  rw [eval_in_basis b, hz, smul_zero, map_zero]

end OAI.NumberTheory.Transcendence.Analytic.Kahler

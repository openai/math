module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module

/-!
# Lefschetz triples

We need a few facts about sl₂ triples (including possibly the zero triple) in
not-necessarily-finite-dimensional representations with nilpotent raising and
lowering operators. For Kähler identities and Hodge-Riemann positivity, we are
particularly interested in the Weyl element `weyl` (a product of three unipotents).
Two key facts: its action on primitives is a divided power of raising, and
conjugation by its inverse carries an operator of weight 1 commuting with raising to
the bracket [lowering, operator].

Our sign convention for the Weyl element takes the second to the first standard
basis vector (raising upper triangular).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

attribute [local instance 100] LieRing.ofAssociativeRing

open Module Module.End

variable (K M : Type*) [Field K] [AddCommGroup M] [Module K M]

/-- Lefschetz triple on a vector space. -/
structure LefTriple where
  h : End K M
  e : End K M
  f : End K M
  he : ⁅h, e⁆ = (2 : K) • e
  hf : ⁅h, f⁆ = (-2 : K) • f
  ef : ⁅e, f⁆ = h
  nil_e : IsNilpotent e
  nil_f : IsNilpotent f

namespace LefTriple

variable {K M}

/-! ### Nilpotent exponentials -/

/-- `IsNilpotent.exp` for endomorphisms, using only scalar multiplication in `K`. -/
def exp (a : End K M) : End K M :=
  ∑ i ∈ Finset.range (nilpotencyClass a), (i.factorial : K)⁻¹ • (a ^ i)

section
variable [CharZero K] {a b : End K M}

private lemma rat_coeff [Module ℚ M] (i : ℕ) (x : M) :
    (i : ℚ)⁻¹ • x = (i : K)⁻¹ • x := by
  rw [← algebraMap_smul K (R := ℚ), map_inv₀, map_natCast]

lemma exp_eq [Module ℚ M] (a : End K M) : exp a = IsNilpotent.exp a := by
  exact Finset.sum_congr rfl fun i _ ↦ (rat_coeff (K := K) _ _).symm

lemma exp_apply_eq_sum (ha : IsNilpotent a) {x : M} {n : ℕ}
    (hx : (a ^ n) x = 0) :
    exp a x = ∑ i ∈ Finset.range n, (i.factorial : K)⁻¹ • (a ^ i) x := by
  let := Module.restrictScalars ℚ K M
  rw [exp_eq]
  exact (ha.exp_smul_eq_sum (m := x) (k := n) hx).trans
    (Finset.sum_congr rfl fun i _ ↦ rat_coeff (K := K) _ _)

lemma exp_add (ha : IsNilpotent a) (hb : IsNilpotent b) (hab : Commute a b) :
    exp (a + b) = exp a * exp b := by
  let := Module.restrictScalars ℚ K M
  rw [exp_eq, exp_eq, exp_eq]
  exact IsNilpotent.exp_add_of_commute hab ha hb

lemma exp_neg (ha : IsNilpotent a) :
    exp a * exp (-a) = 1 := by
  let := Module.restrictScalars ℚ K M
  rw [exp_eq, exp_eq]
  exact ha.exp_mul_exp_neg_self

/-- Exponential as an automorphism of the vector space. -/
def expEquiv (a : End K M) (ha : IsNilpotent a) : M ≃ₗ[K] M :=
  .ofLinearMap (exp a) (exp (-a)) (exp_neg ha) (by
    have r := exp_neg ha.neg
    rw [neg_neg] at r
    exact r)

variable {N : Type*} [AddCommGroup N] [Module K N]

lemma exp_intertwine {c : End K N} (ha : IsNilpotent a) (hc : IsNilpotent c)
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (φ : F) (hφ : ∀ x, φ (a x) = c (φ x)) (x : M) :
    φ (exp a x) = exp c (φ x) := by
  obtain ⟨n, hn⟩ := ha
  have h (i : ℕ) : φ ((a ^ i) x) = (c ^ i) (φ x) := by
    induction i with
    | zero => rw [pow_zero, pow_zero, one_apply, one_apply]
    | succ i ih => rw [pow_succ', pow_succ', mul_apply, mul_apply, hφ, ih]
  have hx : (a ^ n) x = 0 := by rw [hn]; rfl
  have hx' : (c ^ n) (φ x) = 0 := by rw [← h, hx, map_zero]
  rw [exp_apply_eq_sum ⟨n, hn⟩ hx, exp_apply_eq_sum hc hx', map_sum]
  let := Module.restrictScalars ℚ K M
  let := Module.restrictScalars ℚ K N
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← rat_coeff, map_rat_smul, h, rat_coeff (K := K)]

open LieAlgebra (ad)

/-- Adjoint conjugation formula. -/
lemma exp_ad (ha : IsNilpotent a) (b : End K M) (x : M) :
    exp a (b x) = exp (ad K _ a) b (exp a x) := by
  let R := LinearMap.mulRight K a
  let L := LinearMap.mulLeft K a
  let A := ad K _ a
  have hnA : IsNilpotent A := LieAlgebra.ad_nilpotent_of_nilpotent ha
  have hnL : IsNilpotent L := ha.map (Algebra.lmul K _)
  have hA : A = L - R := rfl
  have hL : L = R + A := by rw [hA, add_comm, sub_add_cancel]
  have hc : Commute R A := by
    rw [hA]
    exact (LinearMap.commute_mulLeft_right _ _).symm.sub_right (.refl R)
  have hLX : exp L b x = exp a (b x) :=
    exp_intertwine hnL ha (LinearMap.applyₗ (R := K) x) (fun _ ↦ rfl) b
  obtain ⟨n, hn⟩ := ha
  have hR : R ^ n = 0 := by simp [R, LinearMap.pow_mulRight, hn]
  rw [← hLX, hL, exp_add ⟨n, hR⟩ hnA hc, mul_apply]
  suffices ∀ c, exp R c x = c (exp a x) from this _
  intro c
  have hRc : (R ^ n) c = 0 := by rw [hR]; rfl
  have hx : (a ^ n) x = 0 := by rw [hn]; rfl
  rw [exp_apply_eq_sum ⟨n, hR⟩ hRc, exp_apply_eq_sum ⟨n, hn⟩ hx,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold R
  rw [LinearMap.pow_mulRight, LinearMap.smul_apply, map_smul]
  rfl

lemma exp_apply_one (ha : IsNilpotent a) {x : M} (hx : a x = 0) :
    exp a x = x := by
  have hx' : (a ^ 1) x = 0 := by rw [pow_one, hx]
  rw [exp_apply_eq_sum ha hx']
  simp

lemma exp_apply_three (ha : IsNilpotent a) {x y z : M}
    (h : a x = y) (h' : a y = z) (h'' : a z = 0) :
    exp a x = x + y + (2 : K)⁻¹ • z := by
  have hx : (a ^ 3) x = 0 := by
    rw [pow_succ, mul_apply, h, sq, mul_apply, h', h'']
  rw [exp_apply_eq_sum ha hx, Finset.sum_range_succ, Finset.sum_range_succ]
  simp [Nat.factorial, sq, mul_apply, h, h']

lemma exp_apply_two (ha : IsNilpotent a) {x y : M}
    (h : a x = y) (h' : a y = 0) :
    exp a x = x + y := by
  rw [exp_apply_three ha h h' (map_zero a), smul_zero, add_zero]

end

/-! ### Conjugation by the Weyl element -/

open LieAlgebra (ad)

variable (T : LefTriple K M)

lemma ad_nil {a : End K M} (ha : IsNilpotent a) : IsNilpotent (ad K _ a) :=
  LieAlgebra.ad_nilpotent_of_nilpotent ha

/-- The corresponding action on endomorphisms. -/
def adjoint : LefTriple K (End K M) where
  h := ad K _ T.h
  e := ad K _ T.e
  f := ad K _ T.f
  he := by rw [← LieHom.map_lie, T.he, map_smul]
  hf := by rw [← LieHom.map_lie, T.hf, map_smul]
  ef := by rw [← LieHom.map_lie, T.ef]
  nil_e := ad_nil T.nil_e
  nil_f := ad_nil T.nil_f

section
variable [CharZero K]

/-- Weyl element. -/
def weyl : M ≃ₗ[K] M :=
  expEquiv (-T.f) T.nil_f.neg ≪≫ₗ expEquiv T.e T.nil_e ≪≫ₗ expEquiv (-T.f) T.nil_f.neg

lemma weyl_apply (x : M) :
    T.weyl x = exp (-T.f) (exp T.e (exp (-T.f) x)) := rfl

lemma weyl_adjoint (a : End K M) (x : M) :
    T.weyl (a x) = T.adjoint.weyl a (T.weyl x) := by
  rw [weyl_apply, exp_ad T.nil_f.neg a, exp_ad T.nil_e, exp_ad T.nil_f.neg, map_neg]
  rfl

lemma weyl_intertwine {N : Type*} [AddCommGroup N] [Module K N] (U : LefTriple K N)
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (φ : F) (he : ∀ x, φ (T.e x) = U.e (φ x)) (hf : ∀ x, φ (T.f x) = U.f (φ x)) (x : M) :
    φ (T.weyl x) = U.weyl (φ x) := by
  have hf' (y : M) : φ ((-T.f) y) = (-U.f) (φ y) := by
    rw [LinearMap.neg_apply, map_neg, hf, LinearMap.neg_apply]
  rw [weyl_apply, weyl_apply, exp_intertwine T.nil_f.neg U.nil_f.neg φ hf',
    exp_intertwine T.nil_e U.nil_e φ he, exp_intertwine T.nil_f.neg U.nil_f.neg φ hf']

lemma weyl_adjoint_h : T.adjoint.weyl T.h = -T.h := by
  let E := T.adjoint.e
  let F := -T.adjoint.f
  let c := (-2 : K)
  have eH : E T.h = c • T.e := by
    change ⁅T.e, T.h⁆ = _
    rw [← lie_skew, T.he]
    exact (neg_smul _ _).symm
  have fH : F T.h = c • T.f :=
    (lie_skew _ _).trans T.hf
  have eE : E T.e = 0 := lie_self _
  have fF : F T.f = 0 := neg_eq_zero.mpr (lie_self _)
  have eF : E T.f = T.h := T.ef
  have nF : IsNilpotent F := T.adjoint.nil_f.neg
  have nE : IsNilpotent E := T.adjoint.nil_e
  have fH' : exp F T.h = T.h + c • T.f :=
    exp_apply_two nF fH (by rw [map_smul, fF, smul_zero])
  have next : exp E (T.h + c • T.f) = -T.h + c • T.f := by
    rw [map_add, exp_apply_two nE eH (by rw [map_smul, eE, smul_zero]), map_smul,
      exp_apply_three nE eF eH (by rw [map_smul, eE, smul_zero])]
    have aux : (2 : K)⁻¹ * c = -1 := by unfold c; field_simp
    rw [smul_smul, aux]
    unfold c
    module
  change exp F (exp E (exp F T.h)) = _
  rw [fH', next, map_add, map_neg, fH', map_smul, exp_apply_one nF fF]
  abel

lemma h_weyl (x : M) : T.h (T.weyl x) = -T.weyl (T.h x) := by
  rw [weyl_adjoint T T.h, T.weyl_adjoint_h, LinearMap.neg_apply, neg_neg]

lemma h_weyl_of {x : M} {r : K} (hx : T.h x = r • x) :
    T.h (T.weyl x) = (-r) • T.weyl x := by
  rw [T.h_weyl, hx, map_smul, neg_smul]

lemma h_weyl_symm (x : M) : T.h (T.weyl.symm x) = -T.weyl.symm (T.h x) := by
  apply T.weyl.injective
  rw [map_neg, T.weyl.apply_symm_apply, ← neg_eq_iff_eq_neg, ← T.h_weyl, T.weyl.apply_symm_apply]

end

/-! ### Weight calculations -/

lemma h_step {a : End K M} {r c : K} {x : M} (ha : ⁅T.h, a⁆ = c • a)
    (hx : T.h x = r • x) : T.h (a x) = (r + c) • a x := by
  have q : T.h (a x) - a (T.h x) = c • a x := LinearMap.congr_fun ha x
  rw [hx, map_smul, sub_eq_iff_eq_add] at q
  rw [q, add_smul, add_comm]

lemma h_pow {a : End K M} {r c : K} {x : M} (ha : ⁅T.h, a⁆ = c • a)
    (hx : T.h x = r • x) (n : ℕ) :
    T.h ((a ^ n) x) = (r + n * c) • (a ^ n) x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_apply, T.h_step ha ih, Nat.cast_succ, add_mul, one_mul, add_assoc]

lemma e_f {x : M} {r : K} (hx : T.h x = r • x) :
    T.e (T.f x) = r • x + T.f (T.e x) :=
  sub_eq_iff_eq_add.mp <| (LinearMap.congr_fun T.ef x).trans hx

lemma e_pow_succ_f {n : ℕ} {x : M} {r : K} (hx : T.h x = r • x) (hn : (T.e ^ n) x = 0) :
    (T.e ^ (n+1)) (T.f x) = 0 := by
  induction n generalizing x r with
  | zero =>
    rw [pow_zero, one_apply] at hn
    rw [hn, map_zero, map_zero]
  | succ n ih =>
    have hn' : (T.e ^ n) (T.e x) = 0 := by rw [← mul_apply, ← pow_succ]; exact hn
    rw [pow_succ, mul_apply, T.e_f hx, map_add, map_smul, hn, ih (T.h_step T.he hx) hn',
      smul_zero, add_zero]

lemma exists_weight_projection (H : End K M) (r : K) :
    ∃ P : End K M, (∀ x, H x = r • x → P x = x) ∧
      (∀ s, s ≠ r → ∀ x, H x = s • x → P x = 0) := by
  obtain ⟨U, hle, hc⟩ := (H.eigenspaces_iSupIndep r).symm.exists_isCompl
  refine ⟨Submodule.projection _ _ hc.symm, ?_, ?_⟩
  · exact fun x hx ↦ Submodule.projection_apply_left hc.symm ⟨x, mem_eigenspace_iff.mpr hx⟩
  · intro s hs x hx
    apply Submodule.projection_apply_of_mem_right
    have : H.eigenspace s ≤ U := le_trans (le_iSup₂_of_le s hs le_rfl) hle
    exact this (mem_eigenspace_iff.mpr hx)

/-! ### Weyl action on primitives -/

variable [CharZero K]

private lemma proj_exp {s : K} {P : End K M}
    (hP : ∀ x, T.h x = s • x → P x = x)
    (hP' : ∀ t, t ≠ s → ∀ x, T.h x = t • x → P x = 0)
    {a : End K M} (na : IsNilpotent a)
    {c : K} (ha : ⁅T.h, a⁆ = c • a) (hc : c ≠ 0)
    {x : M} {r : K} (hx : T.h x = r • x)
    (n : ℕ) (hs : r + n * c = s) :
    P (exp a x) = (n.factorial : K)⁻¹ • (a ^ n) x := by
  obtain ⟨m, hm⟩ := na
  let l := max m (n+1)
  have hx' : (a ^ l) x = 0 := by rw [pow_eq_zero_of_le (show m ≤ l from le_max_left ..) hm]; rfl
  have hn : n ∈ Finset.range l := Finset.mem_range.mpr (le_max_right m (n+1))
  rw [exp_apply_eq_sum ⟨m, hm⟩ hx', map_sum, Finset.sum_eq_single_of_mem n hn]
  · rw [map_smul, hP _ (hs ▸ T.h_pow ha hx n)]
  · intro i _ hi
    have hi' : r + (i : K) * c ≠ s := by
      intro h
      exact hi (Nat.cast_injective <| mul_right_cancel₀ hc <|
        add_left_cancel <| h.trans hs.symm)
    rw [map_smul, hP' _ hi' _ (T.h_pow ha hx i), smul_zero]

lemma weyl_of_lowest {n : ℕ} {x : M} (hx : T.h x = (-(n : K)) • x) (hf : T.f x = 0) :
    T.weyl x = (n.factorial : K)⁻¹ • (T.e ^ n) x := by
  obtain ⟨P, hp, hp'⟩ := exists_weight_projection T.h (n : K)
  have eq : exp T.f (T.weyl x) = exp T.e x := by
    have hf' : (-T.f) x = 0 := by rw [LinearMap.neg_apply, hf, neg_zero]
    rw [weyl_apply, exp_apply_one T.nil_f.neg hf', ← mul_apply, exp_neg T.nil_f, one_apply]
  have hw := T.h_weyl_of hx
  rw [neg_neg] at hw
  rw [← T.proj_exp hp hp' T.nil_e T.he (by norm_num) hx n (by ring), ← eq,
    T.proj_exp hp hp' T.nil_f T.hf (by norm_num) hw 0 (by simp)]
  simp

lemma f_of_primitive {n : ℕ} {x : M} (hx : T.h x = (-(n : K)) • x)
    (he : (T.e ^ (n+1)) x = 0) :
    T.f x = 0 := by
  suffices ∀ m : ℕ, (T.f ^ m) x = 0 → T.f x = 0 by
    obtain ⟨m, hm⟩ := T.nil_f
    exact this m (by rw [hm]; rfl)
  intro m hm
  induction m generalizing n x with
  | zero =>
    rw [pow_zero, one_apply] at hm
    rw [hm, map_zero]
  | succ m ih =>
    let r := n+2
    have hy : T.h (T.f x) = (-(r : K)) • T.f x := by
      rw [T.h_step T.hf hx]
      simp only [r, Nat.cast_add, Nat.cast_ofNat, neg_add]
    have he1 : (T.e ^ r) (T.f x) = 0 := T.e_pow_succ_f hx he
    have he2 : (T.e ^ (r+1)) (T.f x) = 0 := by rw [pow_succ', mul_apply, he1, map_zero]
    rw [pow_succ, mul_apply] at hm
    apply T.weyl.injective
    rw [T.weyl_of_lowest hy (ih hy he2 hm), he1, smul_zero, map_zero]

lemma weyl_of_primitive {n : ℕ} {x : M} (hx : T.h x = (-(n : K)) • x)
    (he : (T.e ^ (n+1)) x = 0) :
    T.weyl x = (n.factorial : K)⁻¹ • (T.e ^ n) x :=
  T.weyl_of_lowest hx (T.f_of_primitive hx he)

/-- Injectivity part of hard Lefschetz. -/
lemma eq_zero_of_primitive {n : ℕ} {x : M} (hx : T.h x = (-(n : K)) • x)
    (he : (T.e ^ n) x = 0) : x = 0 := by
  have he' : (T.e ^ (n+1)) x = 0 := by rw [pow_succ', mul_apply, he, map_zero]
  apply T.weyl.injective
  rw [T.weyl_of_primitive hx he', he, smul_zero, map_zero]

/-! ### Commutation criteria -/

lemma weyl_f_of_weight_one {x : M} (hx : T.h x = x) (he : T.e x = 0) :
    T.weyl (T.f x) = x := by
  have hx' : T.h x = (1 : K) • x := by rw [one_smul, hx]
  have hy : T.h (T.f x) = (-(↑(1 : ℕ) : K)) • T.f x := by rw [T.h_step T.hf hx']; norm_num
  have ee : T.e (T.f x) = x := by rw [T.e_f hx', he, map_zero, add_zero, one_smul]
  rw [T.weyl_of_primitive hy (by rw [sq, mul_apply, ee, he])]
  simp [ee]

lemma weyl_operator_of_weight_one {d : End K M}
    (hd : ⁅T.h, d⁆ = d) (he : ⁅T.e, d⁆ = 0) (x : M) :
    d (T.weyl x) = T.weyl (⁅T.f, d⁆ x) := by
  have hw : T.adjoint.weyl ⁅T.f, d⁆ = d :=
    T.adjoint.weyl_f_of_weight_one hd he
  rw [T.weyl_adjoint ⁅_, _⁆, hw]

lemma commute_f {a : End K M} (hh : Commute T.h a) (he : Commute T.e a) :
    Commute T.f a := by
  have hx : T.adjoint.h a = (-(↑(0 : ℕ) : K)) • a := by
    rw [Nat.cast_zero, neg_zero, zero_smul]
    exact sub_eq_zero.mpr hh
  have he' : (T.adjoint.e ^ (0+1)) a = 0 := by
    rw [show 0 + 1 = 1 from rfl, pow_one]
    exact sub_eq_zero.mpr he
  exact sub_eq_zero.mp (T.adjoint.f_of_primitive hx he')

/-- Uniqueness of lowering operator for fixed raising and grading. -/
lemma f_unique (a : End K M) (hh : ⁅T.h, a⁆ = (-2 : K) • a) (he : ⁅T.e, a⁆ = T.h) :
    a = T.f := by
  have hx : T.adjoint.h (a - T.f) = (-(↑(2 : ℕ) : K)) • (a - T.f) := by
    rw [Nat.cast_ofNat, smul_sub, ← hh, ← T.hf]
    exact map_sub T.adjoint.h _ _
  have he' : T.adjoint.e (a - T.f) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (he.trans T.ef.symm)
  exact sub_eq_zero.mp (T.adjoint.eq_zero_of_primitive hx (by rw [sq, mul_apply, he', map_zero]))

end LefTriple
end OAI.NumberTheory.Transcendence.Analytic.Kahler

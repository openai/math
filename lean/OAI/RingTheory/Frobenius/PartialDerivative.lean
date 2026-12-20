module

public import OAI.RingTheory.Frobenius.Lift
public import OAI.RingTheory.AbsoluteDerivation.Basic

/-!
# Derivations in p-coordinates

A p-basis gives partial derivatives, and all absolute derivations admit
a unique expansion in this basis.
-/

@[expose] public section

namespace OAI.RingTheory.Frobenius

open Function

variable {R S : Type*} [CommRing R] [CommRing S]
variable {p : ℕ} [CharP R p]
variable {ι : Type*}

theorem IsPSpanning.evals_injective [Finite ι] {x : ι → R} (hx : IsPSpanning p x)
    (f : R →+* S) : Injective (AbsoluteDerivation.evals f x) := by
  intro D E h
  refine AbsoluteDerivation.dual_injective (hx.ringHom_ext ?_ ?_)
  · intro a
    exact TrivSqZeroExt.ext rfl
      ((D.apply_pow_charP_eq_zero p a).trans (E.apply_pow_charP_eq_zero p a).symm)
  · intro i
    exact TrivSqZeroExt.ext rfl (congrFun h i)

namespace IsPBasis

noncomputable section

variable [Fact p.Prime]

section
variable [Finite ι] {x : ι → R}

open TrivSqZeroExt in
/-- A derivation out of `R` is exactly a choice of values on a p-basis. -/
theorem evals_bijective (hx : IsPBasis p x) (f : R →+* S) :
    Bijective (AbsoluteDerivation.evals f x) := by
  refine ⟨hx.spanning.evals_injective _, fun v ↦ ?_⟩
  let σ : DualNumber S →+* S := (fstHom S S S).toRingHom
  have hchar : (p : S) = 0 := by
    rw [← map_natCast f, CharP.cast_eq_zero R p, map_zero]
  have hker (a : DualNumber S) (ha : a.fst = 0) : a ^ p = 0 := by
    ext
    · simp [ha, NeZero.ne]
    · rw [snd_pow, nsmul_eq_mul, hchar, zero_mul, snd_zero]
  obtain ⟨g, ⟨hg, he⟩, -⟩ := hx.existsUnique_lift σ (fun s ↦ ⟨(s, 0), rfl⟩) hker
    (by ext <;> simp [hchar]) f (fun i ↦ (f (x i), v i)) (fun _ ↦ rfl)
  have hf (r : R) : (g r).fst = f r := DFunLike.congr_fun hg r
  refine ⟨AbsoluteDerivation.ofDual g hf, ?_⟩
  funext i
  rw [AbsoluteDerivation.evals_apply, AbsoluteDerivation.ofDual_apply, he]
  rfl

/-- Coordinates on derivations by evaluation at a p-basis. -/
def evalsEquiv (hx : IsPBasis p x) (f : R →+* S) : AbsoluteDerivation f ≃ₗ[S] (ι → S) :=
  LinearEquiv.ofBijective _ (hx.evals_bijective f)

@[simp]
theorem evalsEquiv_apply (hx : IsPBasis p x) (f : R →+* S) (D : AbsoluteDerivation f) (i : ι) :
    hx.evalsEquiv f D i = D (x i) := rfl

@[simp]
theorem evalsEquiv_symm_apply (hx : IsPBasis p x) (f : R →+* S) (v : ι → S) (i : ι) :
    (hx.evalsEquiv f).symm v (x i) = v i :=
  congrFun ((hx.evalsEquiv f).apply_symm_apply v) i

open Classical in
/-- Partial derivative in p-coordinates. -/
def partialDerivative (hx : IsPBasis p x) (i : ι) : AbsoluteDerivation (RingHom.id R) :=
  (hx.evalsEquiv _).symm (fun j ↦ if j = i then 1 else 0)

theorem partialDerivative_x [DecidableEq ι] (hx : IsPBasis p x) (i j : ι) :
    hx.partialDerivative i (x j) = if j = i then 1 else 0 := by
  simp [partialDerivative]

@[simp]
theorem partialDerivative_self (hx : IsPBasis p x) (i : ι) : hx.partialDerivative i (x i) = 1 := by
  classical
  simp [partialDerivative_x]

@[simp]
theorem partialDerivative_of_ne (hx : IsPBasis p x) {i j : ι} (h : i ≠ j) :
    hx.partialDerivative i (x j) = 0 := by
  classical
  simp [partialDerivative_x, Ne.symm h]

/-- Partial derivatives are natural when the p-basis maps to a p-basis. -/
theorem map_partialDerivative [CharP S p] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (hx : IsPBasis p x) (f : F) (hy : IsPBasis p (fun i ↦ f (x i))) (i : ι) (a : R) :
    f (hx.partialDerivative i a) = hy.partialDerivative i (f a) := by
  classical
  let g : R →+* S := f
  have : (AbsoluteDerivation.postcomp g _ (hx.partialDerivative i) : AbsoluteDerivation g) =
      AbsoluteDerivation.precomp _ g (hy.partialDerivative i) := by
    apply hx.spanning.evals_injective g
    funext j
    change f (hx.partialDerivative i (x j)) = hy.partialDerivative i (f (x j))
    rw [hx.partialDerivative_x, apply_ite f, map_one, map_zero]
    exact (hy.partialDerivative_x i j).symm
  exact DFunLike.congr_fun this a

end

variable [Fintype ι] {x : ι → R}

/-- Chain rule / expansion in partial derivatives. -/
theorem absoluteDerivation_eq_sum (hx : IsPBasis p x) {f : R →+* S}
    (D : AbsoluteDerivation f) (r : R) :
    D r = ∑ i, f (hx.partialDerivative i r) * D (x i) := by
  classical
  let d (i : ι) : AbsoluteDerivation f := AbsoluteDerivation.postcomp f _ (hx.partialDerivative i)
  have deq : D = ∑ i, D (x i) • d i := by
    apply hx.spanning.evals_injective f
    funext j
    simp [d, partialDerivative_x, apply_ite f]
  conv_lhs => rw [deq]
  simp [d, mul_comm]

end

end IsPBasis

/-! ## Effect on expansions -/

section
variable [Finite ι] [DecidableEq ι]

omit [CharP R p] in
private theorem pMonomial_derivative [NeZero p] (x : ι → R)
    (D : AbsoluteDerivation (RingHom.id R)) (i : ι) (hD : ∀ j, D (x j) = if j = i then 1 else 0)
    (e : ι → Fin p) :
    D (pMonomial x e) = (e i).val * pMonomial x (e - Pi.single i 1) ∧
      x i * D (pMonomial x e) = (e i).val * pMonomial x e := by
  cases nonempty_fintype ι
  let c (v : ι → Fin p) := ∏ j ∈ Finset.univ.erase i, x j ^ (v j).val
  have mon (v : ι → Fin p) : pMonomial x v = x i ^ (v i).val * c v := by
    rw [pMonomial_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have d0 : D (c e) = 0 :=
    D.constants.prod_mem fun j hj ↦ D.constants.pow_mem
      ((hD j).trans (ite_eq_right (Finset.mem_erase.mp hj).1)) _
  have cc : c (e - Pi.single i 1) = c e := Finset.prod_congr rfl fun j hj ↦ by
    rw [Pi.sub_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, sub_zero]
  simp only [mon, cc, D.leibniz, D.leibniz_pow, hD, ite_true, d0, mul_zero, zero_add,
    RingHom.id_apply, mul_one, Pi.sub_apply, Pi.single_eq_same]
  by_cases h : e i = 0
  · simp [h]
  rw [Fin.val_sub_one_of_ne_zero h, mul_assoc]
  refine ⟨rfl, ?_⟩
  rw [mul_left_comm (x i), ← mul_assoc (x i), ← pow_succ',
    Nat.sub_add_cancel (Fin.val_pos_iff.mpr ((Fin.zero_le _).lt_of_ne (Ne.symm h)))]

omit [CharP R p] in
/-- Lowering formula, with exponents considered modulo p
(when the lowered exponent wraps around, the coefficient is zero). -/
theorem derivation_pMonomial [NeZero p] (D : AbsoluteDerivation (RingHom.id R))
    (x : ι → R) (i : ι)
    (hD : ∀ j, D (x j) = if j = i then 1 else 0) (e : ι → Fin p) :
    D (pMonomial x e) = (e i).val * pMonomial x (e - Pi.single i 1) :=
  (pMonomial_derivative x D i hD e).1

omit [CharP R p] in
theorem euler_pMonomial [NeZero p] (D : AbsoluteDerivation (RingHom.id R))
    (x : ι → R) (i : ι)
    (hD : ∀ j, D (x j) = if j = i then 1 else 0) (e : ι → Fin p) :
    x i * D (pMonomial x e) = (e i).val * pMonomial x e :=
  (pMonomial_derivative x D i hD e).2

variable [Fact p.Prime]

theorem derivation_pSum (D : AbsoluteDerivation (RingHom.id R)) (x : ι → R) (i : ι)
    (hD : ∀ j, D (x j) = if j = i then 1 else 0) (c : (ι → Fin p) → R) :
    D (pSum p x c) =
      pSum p x (fun e ↦ (e i + 1).val * c (e + Pi.single i 1)) := by
  cases nonempty_fintype ι
  rw [pSum_eq, pSum_eq, map_sum, ← Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : Fin p)))]
  apply Finset.sum_congr rfl
  intro e _
  have np (n : ℕ) : (n : R) ^ p = n := map_natCast (frobeniusPower R p) _
  rw [D.leibniz, D.apply_pow_charP_eq_zero, derivation_pMonomial D x i hD]
  simp [np, mul_pow, mul_assoc, mul_left_comm]

namespace IsPBasis

variable {x : ι → R}

theorem partialDerivative_pMonomial (hx : IsPBasis p x) (i : ι) (e : ι → Fin p) :
    hx.partialDerivative i (pMonomial x e) = (e i).val * pMonomial x (e - Pi.single i 1) :=
  derivation_pMonomial _ _ i (hx.partialDerivative_x i) e

theorem coeff_partialDerivative (hx : IsPBasis p x) (i : ι) (r : R) (e : ι → Fin p) :
    hx.coeff (hx.partialDerivative i r) e = (e i + 1).val * hx.coeff r (e + Pi.single i 1) := by
  obtain ⟨c, rfl⟩ := hx.spanning r
  rw [derivation_pSum _ _ i (hx.partialDerivative_x i), coeff_pSum, coeff_pSum]

end IsPBasis

end

variable [Fact p.Prime]

theorem exists_int_mul_fin_eq_one (R : Type*) [CommRing R] [CharP R p]
    {a : Fin p} (ha : a ≠ 0) : ∃ n : ℤ, (n : R) * a.val = 1 := by
  have h : Nat.Coprime p a.val := (Fact.out (p := p.Prime)).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Fin.val_pos_iff.mpr ((Fin.zero_le _).lt_of_ne ha.symm)) a.isLt)
  use p.gcdB a.val
  rw [mul_comm]
  simpa [CharP.cast_eq_zero R p, h.gcd_eq_one] using
    congrArg (Int.cast (R := R)) (Nat.gcd_eq_gcd_ab p a.val).symm

namespace IsPBasis

variable [Finite ι] {x : ι → R}

theorem partialDerivative_eq_zero_iff (hx : IsPBasis p x) (i : ι) (r : R) :
    hx.partialDerivative i r = 0 ↔ ∀ e, e i ≠ 0 → hx.coeff r e = 0 := by
  classical
  constructor
  · intro h e he
    have h' := hx.coeff_partialDerivative i r (e - Pi.single i 1)
    rw [h, coeff_zero, Pi.zero_apply, Pi.sub_apply, Pi.single_eq_same,
      sub_add_cancel, sub_add_cancel] at h'
    obtain ⟨n, hn⟩ := exists_int_mul_fin_eq_one R he
    rw [← one_mul (hx.coeff _ _), ← hn, mul_assoc, ← h', mul_zero]
  · intro h
    apply hx.coeff_injective
    funext e
    rw [coeff_partialDerivative, coeff_zero, Pi.zero_apply]
    by_cases he : e i + 1 = 0
    · simp [he]
    rw [h (e + Pi.single i 1) (by simpa using he), mul_zero]

/-- Vanishing of all partial derivatives detects p-th powers. -/
theorem partialDerivative_all_zero_iff (hx : IsPBasis p x) (r : R) :
    (∀ i, hx.partialDerivative i r = 0) ↔ ∃ s : R, s ^ p = r := by
  classical
  constructor
  · intro h
    use hx.coeff r 0
    apply hx.coeff_injective
    rw [hx.coeff_pow]
    funext e
    by_cases he : e = 0
    · rw [he, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact ((hx.partialDerivative_eq_zero_iff i r).mp (h i) e hi).symm
  · rintro ⟨s, rfl⟩ i
    exact AbsoluteDerivation.apply_pow_charP_eq_zero _ _ _

theorem partialDerivative_commute (hx : IsPBasis p x) (i j : ι) (r : R) :
    hx.partialDerivative i (hx.partialDerivative j r) =
      hx.partialDerivative j (hx.partialDerivative i r) := by
  classical
  by_cases h : i = j
  · rw [h]
  apply hx.coeff_injective
  funext e
  simp only [coeff_partialDerivative, Pi.add_apply, Pi.single_eq_of_ne h,
    Pi.single_eq_of_ne (Ne.symm h), add_zero]
  rw [mul_left_comm, add_right_comm]

end IsPBasis

end OAI.RingTheory.Frobenius

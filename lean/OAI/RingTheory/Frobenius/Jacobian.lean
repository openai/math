module

public import OAI.RingTheory.Frobenius.PartialDerivative
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# p-coordinate Jacobians and change of p-basis

We show that derivations exhibiting the Kronecker delta on a family
allow extracting coefficients in p-expansions. Consequently a square
family in a ring already equipped with a p-basis is again a p-basis
if and only if the Jacobian is invertible.
-/

@[expose] public section

namespace OAI.RingTheory.Frobenius

open Function

variable {R S : Type*} [CommRing R] [CommRing S]
variable {p : ℕ} [Fact p.Prime] [CharP R p]
variable {ι κ η : Type*}

namespace IsPBasis

noncomputable section

section
variable [Finite ι] {x : ι → R}

/-- The Jacobian in p-coordinates. Each row consists of the partial derivatives
of a single function. -/
def jacobian (hx : IsPBasis p x) (y : κ → R) : Matrix κ ι R :=
  Matrix.of fun j i ↦ hx.partialDerivative i (y j)

theorem jacobian_apply (hx : IsPBasis p x) (y : κ → R) (j : κ) (i : ι) :
    hx.jacobian y j i = hx.partialDerivative i (y j) := rfl

theorem jacobian_self [DecidableEq ι] (hx : IsPBasis p x) : hx.jacobian x = 1 := by
  ext
  exact hx.partialDerivative_x _ _

theorem map_jacobian [CharP S p] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (hx : IsPBasis p x) (f : F) (hy : IsPBasis p (fun i ↦ f (x i))) (z : κ → R) :
    (hx.jacobian z).map f = hy.jacobian (fun i ↦ f (z i)) :=
  Matrix.ext fun _ _ ↦ hx.map_partialDerivative f hy _ _

end

variable [Fintype ι] {x : ι → R}

theorem map_det_jacobian [CharP S p] [DecidableEq ι] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (hx : IsPBasis p x) (f : F) (hy : IsPBasis p (fun i ↦ f (x i))) (z : ι → R) :
    f (hx.jacobian z).det = (hy.jacobian (fun i ↦ f (z i))).det := by
  rw [← hx.map_jacobian f]
  exact (f : R →+* S).map_det _

/-- Chain rule for a map of rings equipped with p-bases. -/
theorem jacobian_map_chain [CharP S p] [Finite κ] {F : Type*}
    [FunLike F R S] [RingHomClass F R S]
    (hx : IsPBasis p x) (f : F) {y : κ → S} (hy : IsPBasis p y) (z : η → R) :
    hy.jacobian (fun i ↦ f (z i)) = (hx.jacobian z).map f * hy.jacobian (fun i ↦ f (x i)) :=
  Matrix.ext fun j i ↦ hx.absoluteDerivation_eq_sum
    (AbsoluteDerivation.precomp _ (f : R →+* S) (hy.partialDerivative i)) (z j)

/-- Chain rule for change of p-coordinates (from `x` to `y`). -/
theorem jacobian_chain [Finite κ] (hx : IsPBasis p x) {y : κ → R}
    (hy : IsPBasis p y) (z : η → R) :
    hy.jacobian z = hx.jacobian z * hy.jacobian x :=
  hx.jacobian_map_chain (RingHom.id R) hy z

theorem evals_eq_mulVec (hx : IsPBasis p x) (z : κ → R) {f : R →+* S} (D : AbsoluteDerivation f) :
    AbsoluteDerivation.evals f z D =
      ((hx.jacobian z).map f).mulVec (AbsoluteDerivation.evals f x D) :=
  funext fun i ↦ hx.absoluteDerivation_eq_sum D (z i)

theorem evals_surjective_iff (hx : IsPBasis p x) (z : ι → R) (f : R →+* S) [DecidableEq ι] :
    Surjective (AbsoluteDerivation.evals f z) ↔ IsUnit (f (hx.jacobian z).det) := by
  have : ⇑(AbsoluteDerivation.evals f z) =
      ((hx.jacobian z).map f).mulVec ∘ AbsoluteDerivation.evals f x :=
    funext (hx.evals_eq_mulVec z)
  rw [this, (hx.evals_bijective f).surjective.of_comp_iff,
    Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, f.map_det]
  rfl

theorem evals_bijective_iff (hx : IsPBasis p x) (z : ι → R) (f : R →+* S) [DecidableEq ι] :
    Bijective (AbsoluteDerivation.evals f z) ↔ IsUnit (f (hx.jacobian z).det) := by
  constructor
  · exact fun h ↦ (hx.evals_surjective_iff z f).mp h.surjective
  · intro h
    refine ⟨?_, (hx.evals_surjective_iff z f).mpr h⟩
    intro D E hde
    rw [hx.evals_eq_mulVec z D, hx.evals_eq_mulVec z E] at hde
    apply (hx.evals_bijective f).injective
    rw [f.map_det, ← Matrix.isUnit_iff_isUnit_det] at h
    exact Matrix.mulVec_injective_of_isUnit h hde

end

end IsPBasis

/-! ## Coefficient extraction operators -/

section

/-- Composition of `n` elementary operators (lowerings or Euler factors).
Recording the recipe gives a crude bound on derivative use. -/
inductive CoefficientExtractor (y : ι → R)
    (d : ι → AbsoluteDerivation (RingHom.id R)) :
    ℕ → (R → R) → Prop
  | id : CoefficientExtractor y d 0 (fun a ↦ a)
  | lower {n t} (ht : CoefficientExtractor y d n t) (i : ι) (c : ℤ) :
      CoefficientExtractor y d (n + 1) (fun a ↦ t (c * d i a))
  | euler {n t} (ht : CoefficientExtractor y d n t) (i : ι) (c : ℤ) :
      CoefficientExtractor y d (n + 1) (fun a ↦ t (a - c * (y i * d i a)))

namespace CoefficientExtractor

variable {y : ι → R} {d : ι → AbsoluteDerivation (RingHom.id R)}
variable {n : ℕ} {t : R → R}

theorem add (h : CoefficientExtractor y d n t) (a b : R) : t (a + b) = t a + t b := by
  induction h generalizing a b with
  | id => rfl
  | lower _ _ _ ih => dsimp only; rw [map_add, mul_add, ih]
  | euler _ _ _ ih => dsimp only; rw [map_add, mul_add, mul_add, add_sub_add_comm, ih]

theorem pow_mul (h : CoefficientExtractor y d n t) (p : ℕ) [CharP R p] (a b : R) :
    t (a ^ p * b) = a ^ p * t b := by
  induction h generalizing b with
  | id => rfl
  | lower _ _ _ ih =>
    dsimp only
    rw [AbsoluteDerivation.leibniz, AbsoluteDerivation.apply_pow_charP_eq_zero, zero_mul, add_zero,
      RingHom.id_apply, mul_left_comm, ih]
  | euler _ i c ih =>
    dsimp only
    rw [AbsoluteDerivation.leibniz, AbsoluteDerivation.apply_pow_charP_eq_zero, zero_mul, add_zero,
      RingHom.id_apply,
      mul_left_comm (y i), mul_left_comm (c : R), ← mul_sub, ih]

theorem sub (h : CoefficientExtractor y d n t) (a b : R) : t (a - b) = t a - t b :=
  map_sub (AddMonoidHom.mk' _ h.add) _ _

theorem int_mul (h : CoefficientExtractor y d n t) (c : ℤ) (a : R) : t (c * a) = c * t a := by
  simp only [← zsmul_eq_mul]
  exact map_zsmul (AddMonoidHom.mk' _ h.add) _ _

theorem nat_mul (h : CoefficientExtractor y d n t) (c : ℕ) (a : R) : t (c * a) = c * t a := by
  simpa using h.int_mul c a

end CoefficientExtractor

variable [Fintype ι] [DecidableEq ι]
variable (y : ι → R)
    (d : ι → AbsoluteDerivation (RingHom.id R))
variable (hd : ∀ i j, d i (y j) = if j = i then 1 else 0)
include hd

private theorem extract_constant (s : Finset (ι → Fin p)) (hs : 0 ∉ s) :
    ∃ t, CoefficientExtractor y d s.card t ∧ t 1 = 1 ∧ ∀ f ∈ s, t (pMonomial y f) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, .id, rfl, by simp⟩
  | @insert f s hf ih =>
    simp only [Finset.mem_insert, not_or] at hs
    obtain ⟨t, ht, h1, h0⟩ := ih hs.2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hs.1)
    obtain ⟨c, hc⟩ := exists_int_mul_fin_eq_one R hi
    rw [Finset.card_insert_of_notMem hf]
    refine ⟨_, ht.euler i c, by simpa using h1, ?_⟩
    intro g hg
    rw [euler_pMonomial _ _ i (hd i), ht.sub, ht.int_mul, ht.nat_mul]
    rcases Finset.mem_insert.mp hg with rfl | hg
    · rw [← mul_assoc, hc, one_mul, sub_self]
    · rw [h0 g hg, mul_zero, mul_zero, sub_self]

/-- Extract p-th powers of expansion coefficients by boundedly many differentiations. -/
theorem exists_coefficientExtractor (e : ι → Fin p) :
    ∃ t, CoefficientExtractor y d (Fintype.card (ι → Fin p) - 1 + ∑ i, (e i).val) t ∧
      ∀ a, t (pSum p y a) = a e ^ p := by
  induction he : ∑ i, (e i).val using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    by_cases he0 : e = 0
    · subst e
      simp only [Pi.zero_apply, Fin.val_zero, Finset.sum_const_zero] at he
      rw [← he, add_zero]
      obtain ⟨t, ht, h1, h0⟩ := extract_constant y d hd (Finset.univ.erase 0) (by simp)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at ht
      refine ⟨t, ht, fun a ↦ ?_⟩
      rw [pSum_eq]
      apply Eq.trans (b := ∑ f, t (a f ^ p * pMonomial y f))
      · exact map_sum (AddMonoidHom.mk' _ ht.add) _ _
      simp only [ht.pow_mul p]
      rw [Finset.sum_eq_single 0 _ (by simp), pMonomial_zero, h1, mul_one]
      intro f hf h
      rw [h0 f (Finset.mem_erase.mpr ⟨h, hf⟩), mul_zero]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp he0
      change e i ≠ 0 at hi
      obtain ⟨c, hc⟩ := exists_int_mul_fin_eq_one R hi
      have hdeg : (∑ j, ((e - Pi.single i 1 : ι → Fin p) j).val) + 1 = n := by
        have hpos : 0 < (e i).val := Fin.val_pos_iff.mpr ((Fin.zero_le _).lt_of_ne hi.symm)
        have : (∑ j : ι, if j = i then 1 else 0) = 1 := by simp
        rw [← he, ← this, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = i
        · simp [hj, Fin.val_sub_one_of_ne_zero hi, Nat.sub_add_cancel hpos]
        · simp [hj]
      obtain ⟨t, ht, h⟩ := ih _ (Nat.lt_of_succ_le hdeg.le) _ rfl
      rw [← hdeg, ← add_assoc]
      refine ⟨_, ht.lower i c, fun a ↦ ?_⟩
      have np (k : ℕ) : (k : R) ^ p = k := map_natCast (frobeniusPower R p) _
      rw [ht.int_mul, derivation_pSum _ _ i (hd i), h, Pi.sub_apply, Pi.single_eq_same,
        sub_add_cancel, sub_add_cancel, mul_pow, np, ← mul_assoc, hc, one_mul]

end

/-! ## Criteria -/

section
variable [Finite ι] [DecidableEq ι]

/-- Derivations exhibiting independence. -/
theorem isPIndependent_of_absoluteDerivation (p : ℕ) [Fact p.Prime] [CharP R p] [IsReduced R]
    (y : ι → R)
    (d : ι → AbsoluteDerivation (RingHom.id R))
    (hd : ∀ i j, d i (y j) = if j = i then 1 else 0) :
    IsPIndependent p y := by
  cases nonempty_fintype ι
  intro a b hab
  funext e
  obtain ⟨t, -, h⟩ := exists_coefficientExtractor y d hd e
  have : a e ^ p = b e ^ p := by rw [← h, ← h, hab]
  apply sub_eq_zero.mp
  exact IsNilpotent.eq_zero ⟨p, by rw [sub_pow_char, this, sub_self]⟩

namespace IsPBasis

/-- In a ring already equipped with a p-basis of a given size, derivations
suffice to exhibit a new p-basis of the same size. -/
theorem of_absoluteDerivation {x : ι → R} (hx : IsPBasis p x) (y : ι → R)
    (d : ι → AbsoluteDerivation (RingHom.id R))
    (hd : ∀ i j, d i (y j) = if j = i then 1 else 0) :
    IsPBasis p y := by
  have := hx.isReduced
  refine ⟨isPIndependent_of_absoluteDerivation p y d hd, ?_⟩
  cases nonempty_fintype ι
  -- Extraction operators give a left inverse for the transition matrix.
  choose t ht h using exists_coefficientExtractor y d hd (p := p)
  let A : Module.End R ((ι → Fin p) → R) :=
    { toFun := fun a ↦ hx.coeff (pSum p y a)
      map_add' := by intros; rw [pSum_add, coeff_add]
      map_smul' := by intros; rw [pSum_smul, coeff_pow_mul]; rfl }
  let B : Module.End R ((ι → Fin p) → R) :=
    { toFun := fun a e ↦ hx.coeff (t e (pSum p x a)) 0
      map_add' := by
        intro a b
        funext e
        rw [pSum_add, (ht e).add, coeff_add]
        rfl
      map_smul' := by
        intro r a
        funext e
        rw [pSum_smul, (ht e).pow_mul p, coeff_pow_mul]
        rfl }
  have hba : B * A = 1 := LinearMap.ext fun a ↦ funext fun e ↦ by
    change hx.coeff (t e (pSum p x (hx.coeff (pSum p y a)))) 0 = a e
    rw [hx.pSum_coeff, h, hx.coeff_pow, Pi.single_eq_same]
  -- Finite square, hence also right inverse.
  have hab : A * B = 1 := mul_eq_one_comm.mp hba
  exact fun r ↦ ⟨B (hx.coeff r), hx.coeff_injective (DFunLike.congr_fun hab (hx.coeff r))⟩

end IsPBasis
end

theorem isPIndependent_of_evals_surjective (p : ℕ) [Fact p.Prime] [CharP R p]
    [IsReduced R] [Finite ι] (y : ι → R)
    (h : Surjective (AbsoluteDerivation.evals (RingHom.id R) y)) : IsPIndependent p y := by
  classical
  choose d hd using fun i ↦ h (fun j ↦ if j = i then 1 else 0)
  exact isPIndependent_of_absoluteDerivation p y d (fun i j ↦ congrFun (hd i) j)

namespace IsPBasis

theorem isPBasis_iff_evals_surjective [Finite ι] {x : ι → R} (hx : IsPBasis p x) (y : ι → R) :
    IsPBasis p y ↔ Surjective (AbsoluteDerivation.evals (RingHom.id R) y) := by
  classical
  refine ⟨fun h ↦ (h.evals_bijective _).surjective, fun h ↦ ?_⟩
  choose d hd using fun i ↦ h (fun j ↦ if j = i then 1 else 0)
  exact hx.of_absoluteDerivation y d (fun i j ↦ congrFun (hd i) j)

/-- Jacobian criterion for change of p-basis. -/
protected theorem isPBasis_iff [Fintype ι] [DecidableEq ι]
    {x : ι → R} (hx : IsPBasis p x) (y : ι → R) :
    IsPBasis p y ↔ IsUnit (hx.jacobian y).det :=
  (hx.isPBasis_iff_evals_surjective y).trans (hx.evals_surjective_iff y _)

theorem det_jacobian_update [Fintype ι] [DecidableEq ι]
    {x : ι → R} (hx : IsPBasis p x) (i : ι) (a : R) :
    (hx.jacobian (update x i a)).det = hx.partialDerivative i a := by
  let U : Matrix ι ι R := 1
  have hj : hx.jacobian (update x i a) =
      U.updateRow i (∑ j, hx.partialDerivative j a • U j) := by
    ext j k
    by_cases hj : j = i
    · simp [jacobian_apply, hj, U, Matrix.one_apply]
    · simp [jacobian_apply, hj, U, Matrix.one_apply, partialDerivative_x]
  rw [hj, Matrix.det_updateRow_sum U i (fun j ↦ hx.partialDerivative j a)]
  simp [U]

theorem isPBasis_update_iff [Finite ι] [DecidableEq ι]
    {x : ι → R} (hx : IsPBasis p x) (i : ι) (a : R) :
    IsPBasis p (update x i a) ↔ IsUnit (hx.partialDerivative i a) := by
  cases nonempty_fintype ι
  rw [hx.isPBasis_iff, det_jacobian_update]

end IsPBasis

end OAI.RingTheory.Frobenius

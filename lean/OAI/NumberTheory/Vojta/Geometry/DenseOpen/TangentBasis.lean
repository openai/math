module

public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.LinearAlgebra.Determinant
import OAI.NumberTheory.Transcendence.Arith.Gauge.Exact
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Polarization and tangent basis

A nonzero polynomial tensor on copies of the dual of a vector space V
gives a nonzero multilinear form on the dual. Take iterated directional
derivatives at zero in selected slots to detect a nonzero coefficient.
In any basis, the same integrality bound as on the coefficients of
the polynomial is automatically preserved.
Then we specialize to polynomials on (copies of) the tangent space
and bases dual to log differentials.
-/

noncomputable section

open Module MvPolynomial

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.Polar

variable {F V I S : Type} [Field F] [AddCommGroup V] [Module F V]
variable (b e : Basis I F V)

local notation "P" => MvPolynomial (S × I) F

variable [DecidableEq S]

def onVars (s : S) : Dual F V →ₗ[F] S × I → P where
  toFun u si := if s = si.1 then C (u (b si.2)) else 0
  map_add' := by
    intros; funext i; by_cases h : s = i.1 <;> simp [h]
  map_smul' := by
    intros; funext i; by_cases h : s = i.1 <;> simp [h, Algebra.smul_def]

def deriv (s : S) : Dual F V →ₗ[F] Derivation F P P :=
  (mkDerivationEquiv F).toLinearMap ∘ₗ onVars b s

lemma deriv_X (s : S) (u : Dual F V) (si : S × I) :
    deriv b s u (X si) = if s = si.1 then C (u (b si.2)) else 0 :=
  mkDerivation_X ..

def derivL (s : S) : Dual F V →ₗ[F] P →ₗ[F] P where
  toFun u := deriv b s u
  map_add' u v := by rw [map_add]; rfl
  map_smul' r u := by rw [map_smul]; rfl

def tensor : {d : ℕ} → (Fin d → S) →
    P →ₗ[F] MultilinearMap F (fun _ : Fin d => Dual F V) F
  | 0, _ => (MultilinearMap.constLinearEquivOfIsEmpty F F _ F).toLinearMap ∘ₗ lcoeff F 0
  | _ + 1, s => (multilinearCurryLeftEquiv F _ F).symm.toLinearMap ∘ₗ
      (derivL b (s 0)).flip.compr₂ (tensor (Fin.tail s))

lemma tensor_zero (s : Fin 0 → S) (p : P) (u : Fin 0 → Dual F V) :
    tensor b s p u = p.coeff 0 := by rw [tensor]; rfl

lemma tensor_succ {d : ℕ} (s : Fin (d + 1) → S) (p : P) (u : Fin (d + 1) → Dual F V) :
    tensor b s p u = tensor b (Fin.tail s) (deriv b (s 0) (u 0) p) (Fin.tail u) := by
  rw [tensor]; rfl

variable [Fintype I] [DecidableEq I]

lemma deriv_dual (s : S) (i : I) :
    deriv b s (b.dualBasis i) = pderiv (s, i) := by
  apply derivation_ext
  rintro ⟨t, j⟩
  rw [deriv_X, pderiv_X, Pi.single_apply, Basis.dualBasis_apply_self]
  by_cases h : s = t
  · simp [h, apply_ite C]
  · simp [h, Ne.symm h]

lemma tensor_detect [CharZero F] {p : P} {m : S × I →₀ ℕ} (hp : p.coeff m ≠ 0)
    {d : ℕ} (hd : m.degree = d) :
    ∃ (s : Fin d → S) (u : Fin d → Dual F V), tensor b s p u ≠ 0 := by
  induction d generalizing p m with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff m).mp hd
    exact ⟨Fin.elim0, Fin.elim0, by rwa [tensor_zero]⟩
  | succ d ih =>
    have hm : m ≠ 0 := by rintro rfl; simp at hd
    obtain ⟨⟨s, i⟩, h⟩ := Finsupp.support_nonempty_iff.mpr hm
    let m' := m - Finsupp.single (s, i) 1
    have e : m' + Finsupp.single (s, i) 1 = m :=
      Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp h)
    rw [← e, map_add, Finsupp.degree_single] at hd
    have hp' : (pderiv (s, i) p).coeff m' ≠ 0 := by
      rw [coeff_pderiv, e]
      exact mul_ne_zero hp
        (by rw [← Nat.cast_add_one]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    obtain ⟨s', u, h⟩ := ih hp' (Nat.succ_inj.mp hd)
    exact ⟨Fin.cons s s', Fin.cons (b.dualBasis i) u,
      by rwa [tensor_succ, Fin.tail_cons, Fin.tail_cons, Fin.cons_zero, Fin.cons_zero, deriv_dual]⟩

/-- Rebase the polynomial from b to e. -/
@[expose] public def rebase : P →ₐ[F] P :=
  aeval (fun si => ∑ j, C (e.repr (b si.2) j) * X (si.1, j))

omit [DecidableEq S] [DecidableEq I] in
lemma rebase_constant (p : P) : (rebase b e p).coeff 0 = p.coeff 0 := by
  change constantCoeff _ = constantCoeff _
  induction p using MvPolynomial.induction_on with
  | C a => simp [rebase]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i _ => simp [rebase]

lemma rebase_deriv (s : S) (i : I) (p : P) :
    rebase b e (deriv b s (e.dualBasis i) p) = pderiv (s, i) (rebase b e p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rebase]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p tj hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp]
    congr 2
    rcases tj with ⟨t, j⟩
    rw [deriv_X, Basis.dualBasis_apply]
    by_cases h : s = t
    · simp [rebase, h, Pi.single_apply]
    · simp [rebase, h, Ne.symm h]

lemma tensor_mem {A : Subring F} {h : F} {p : P}
    (hp : ∀ m, (rebase b e p).coeff m / h ∈ A)
    {d : ℕ} (s : Fin d → S) (i : Fin d → I) :
    tensor b s p (fun j => e.dualBasis (i j)) / h ∈ A := by
  induction d generalizing p with
  | zero =>
    rw [tensor_zero, ← rebase_constant b e]
    exact hp 0
  | succ d ih =>
    rw [tensor_succ]
    refine ih ?_ (Fin.tail s) (Fin.tail i)
    intro m
    rw [rebase_deriv, coeff_pderiv, ← div_mul_eq_mul_div]
    exact A.mul_mem (hp _) (A.add_mem (natCast_mem A _) A.one_mem)

omit [DecidableEq S] in
public theorem exists_tensor [CharZero F] {p : P} (hp : p ≠ 0) :
    ∃ (d : ℕ) (_ : d ≤ p.totalDegree)
      (t : MultilinearMap F (fun _ : Fin d => Dual F V) F),
      t ≠ 0 ∧ ∀ (e : Basis I F V) (A : Subring F) (h : F),
        (∀ m, (rebase b e p).coeff m / h ∈ A) →
        ∀ i : Fin d → I, t (fun j => e.dualBasis (i j)) / h ∈ A := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, p.coeff m ≠ 0 := by
    by_contra! hc
    exact hp (MvPolynomial.ext _ _ fun m => by simp [hc])
  obtain ⟨s, u, hu⟩ := tensor_detect b hm rfl
  refine ⟨_, le_totalDegree (mem_support_iff.mpr hm), tensor b s p, ?_,
    fun e A h hp i => tensor_mem b e hp s i⟩
  intro he
  exact hu (by rw [he]; rfl)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.Polar

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.Tangent

variable {k F I : Type} [Field k] [Field F] [Algebra k F] [Fintype I] [DecidableEq I]
variable (b e : Basis I F Ω[F⁄k])

/-- Tangent basis dual to given cotangent basis. -/
public def dual : Basis I F (Derivation k F F) :=
  b.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation k F)

public lemma dual_det : (dual b).det (dual e) = (b.det e)⁻¹ := by
  rw [dual, dual, Basis.det_map, ← OAI.NumberTheory.Transcendence.Arith.Gauge.det_dualBasis]
  congr 1
  funext i
  rw [Function.comp_apply, Basis.map_apply, LinearEquiv.symm_apply_apply]

public lemma exists_tensor [CharZero F] {S : Type} {p : MvPolynomial (S × I) F}
    (hp : p ≠ 0) :
    ∃ (d : ℕ) (_ : d ≤ p.totalDegree)
      (t : MultilinearMap F (fun _ : Fin d => Derivation k F F) F),
      t ≠ 0 ∧ ∀ (e : Basis I F Ω[F⁄k]) (A : Subring F) (h : F),
        (∀ m, (Polar.rebase b e p).coeff m / h ∈ A) →
        ∀ i : Fin d → I, h⁻¹ * t (fun j => dual e (i j)) ∈ A := by
  obtain ⟨d, hd, t, ht, ht'⟩ := Polar.exists_tensor b hp
  let u : Dual F Ω[F⁄k] ≃ₗ[F] Derivation k F F :=
    KaehlerDifferential.linearMapEquivDerivation k F
  refine ⟨d, hd, t.compLinearMap (fun _ => u.symm.toLinearMap), ?_, ?_⟩
  · intro hz
    refine ht (MultilinearMap.compLinearMap_injective
      (fun _ => u.symm.toLinearMap) (fun _ => u.symm.surjective) ?_)
    exact hz
  · intro e A h hh i
    rw [mul_comm, ← div_eq_mul_inv, MultilinearMap.compLinearMap_apply]
    have hu : (fun j => u.symm.toLinearMap (dual e (i j))) = fun j => e.dualBasis (i j) := by
      funext j
      rw [dual, Basis.map_apply]
      exact u.symm_apply_apply _
    rw [hu]
    exact ht' e A h hh i

variable {e}

public lemma dual_log {y : I → F} (hy : ∀ i, e i = dlog k (y i)) (i j : I) :
    dual e i (y j) / y j = if i = j then 1 else 0 := by
  rw [dual, Basis.map_apply, div_eq_mul_inv, mul_comm]
  change (y j)⁻¹ • (e.dualBasis i (KaehlerDifferential.D k F (y j))) = _
  rw [← map_smul]
  change e.dualBasis i (dlog k (y j)) = _
  rw [← hy, Basis.dualBasis_apply_self]
  simp only [eq_comm]

public lemma dual_preserves {A : Type} [CommRing A] [Algebra k A] [Algebra A F]
    [IsScalarTower k A F] {z : I → A}
    (het : letI := (aeval (R := k) z).toRingHom.toAlgebra
           Algebra.FormallyEtale (MvPolynomial I k) A)
    (hy : ∀ i, e i = dlog k (algebraMap A F (z i)))
    (i : I) (a : F) (ha : a ∈ (algebraMap A F).range) :
    dual e i a ∈ (algebraMap A F).range := by
  have h : (algebraMap k A).FormalChart z := het
  let φ := ((dual e i).compAlgebraMap A).liftKaehlerDifferential
  have hφ (x : A) : φ (KaehlerDifferential.D k A x) = dual e i (algebraMap A F x) :=
    Derivation.liftKaehlerDifferential_comp_D _ _
  obtain ⟨a, rfl⟩ := ha
  rw [← hφ, ← h.basis.sum_repr (KaehlerDifferential.D k A a), map_sum]
  apply sum_mem
  intro j _
  rw [map_smul, h.basis_apply, hφ, Algebra.smul_def]
  refine mul_mem ⟨_, rfl⟩ ?_
  by_cases he : algebraMap A F (z j) = 0
  · rw [he, map_zero]
    exact zero_mem _
  rw [(div_eq_iff he).mp (dual_log hy i j)]
  refine mul_mem ?_ ⟨_, rfl⟩
  split
  · exact one_mem _
  · exact zero_mem _

def logMonoid (A : Subring F) (D : Derivation k F F) : Submonoid F where
  carrier := {x | D x / x ∈ A}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change D _ / _ ∈ A
    by_cases ex : x = 0
    · simp [ex]
    by_cases ey : y = 0
    · simp [ey]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div,
      mul_div_mul_left _ _ ex, mul_comm x y, mul_div_mul_left _ _ ey]
    exact add_mem hy hx

public lemma dual_log_prod {y : I → F} (hy : ∀ i, e i = dlog k (y i))
    (A : Subring F) (i : I) (h : ∀ x ∈ A, dual e i x ∈ A)
    {u : F} (hu : u ∈ A) (hu' : u⁻¹ ∈ A) :
    dual e i ((∏ j, y j) * u) / ((∏ j, y j) * u) ∈ A := by
  change (∏ j, y j) * u ∈ logMonoid A (dual e i)
  refine mul_mem (prod_mem ?_) ?_
  · intro j _
    change dual e i (y j) / y j ∈ A
    rw [dual_log hy]; split <;> simp
  · change dual e i u / u ∈ A
    rw [div_eq_mul_inv]
    exact mul_mem (h _ hu) hu'

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.Tangent

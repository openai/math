module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie
import OAI.NumberTheory.Transcendence.Exponential.MClass
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Rational periods and markings

Common coordinates for working with the lattice of an abelian variety in
its complex Lie algebra. Intended for matrix manipulations, theta
coordinates, CM purity and deformations in Papers 2–4.

* `A.latticeQ s`: rational span of `A.lattice s`.
* `m : A.Mark s n`: a marking (real period coordinates matching the rational
  lattice). `m.Integral` if matching integrally. Meant for finite index
  type `n`.
* `m.rat`, `m.int`, `m.real`, `m.period`: coordinate maps, from tuples over
  ℚ, ℤ, ℝ, ℂ, respectively. `m.J`: complex structure in marked coordinates.
  In particular the kernel of `m.period` is exactly the antiholomorphic
  eigenspace.
* `m.Rep m' f P`: rational matrix representation of a complex linear map
  of Lie algebras, matching the markings. This encodes a bijection between
  rational lattice respecting maps and rational matrices intertwining the
  complex structures.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AGp

open AlgebraicGeometry Matrix

variable {S : Scheme.{0}} {A : AGp S} {s : S.pt ℂ}

instance : Module ℚ (A.Lie s) := Module.compHom _ (algebraMap ℚ ℂ)

/-- Rational periods. -/
def latticeQ (A : AGp S) (s : S.pt ℂ) : Submodule ℚ (A.Lie s) :=
  Submodule.span ℚ (A.lattice s : Set (A.Lie s))

lemma lattice_le_latticeQ :
    A.lattice s ≤ (A.latticeQ s).restrictScalars ℤ := by
  intro v hv
  change v ∈ Submodule.span ℚ _
  exact Submodule.subset_span hv

lemma mem_latticeQ {v : A.Lie s} :
    v ∈ A.latticeQ s ↔ ∃ n : ℕ, 0 < n ∧ n • v ∈ A.lattice s := by
  rw [latticeQ, Exponential.mem_span_rat_iff, Submodule.span_eq]

/-- Marking of rational homology / periods. -/
@[ext]
structure Mark (A : AGp S) (s : S.pt ℂ) (n : Type*) where
  real : (n → ℝ) ≃ₗ[ℝ] A.Lie s
  mem (v) : real v ∈ A.latticeQ s ↔ ∃ w : n → ℚ, (fun i => (w i : ℝ)) = v

namespace Mark

variable {n : Type*} (m : A.Mark s n)

/-- Integrality of a marking. -/
def Integral : Prop :=
  ∀ v, m.real v ∈ A.lattice s ↔ ∃ w : n → ℤ, (fun i => (w i : ℝ)) = v

lemma real_rat_mem (v : n → ℚ) : m.real (fun i => v i) ∈ A.latticeQ s :=
  (m.mem _).2 ⟨v, rfl⟩

lemma Integral.real_int_mem {m : A.Mark s n} (h : m.Integral) (v : n → ℤ) :
    m.real (fun i => v i) ∈ A.lattice s :=
  (h _).2 ⟨v, rfl⟩

/-- Rational period coordinates. -/
def rat : (n → ℚ) ≃ₗ[ℚ] A.latticeQ s :=
  .ofBijective
    (((m.real.restrictScalars ℚ).toLinearMap ∘ₗ .piMap (fun _ => Algebra.linearMap ℚ ℝ)
      ).codRestrict _ m.real_rat_mem)
    (by
      constructor
      · intro x y e; funext i
        have e1 := m.real.injective (congrArg Subtype.val e)
        exact Rat.cast_injective (congrFun e1 i)
      · intro v
        obtain ⟨x, hx⟩ := (m.mem (m.real.symm v.val)).mp (by simp)
        exact ⟨x, Subtype.ext (m.real.eq_symm_apply.mp hx)⟩)

/-- Integral period coordinates. -/
def int (h : m.Integral) : (n → ℤ) ≃ₗ[ℤ] A.lattice s :=
  .ofBijective
    (((m.real.restrictScalars ℤ).toLinearMap ∘ₗ .piMap (fun _ => Algebra.linearMap ℤ ℝ)
      ).codRestrict _ h.real_int_mem)
    (by
      constructor
      · intro x y e; funext i
        have e1 := m.real.injective (congrArg Subtype.val e)
        exact Int.cast_injective (congrFun e1 i)
      · intro v
        obtain ⟨x, hx⟩ := (h (m.real.symm v.val)).mp (by simp)
        exact ⟨x, Subtype.ext (m.real.eq_symm_apply.mp hx)⟩)

lemma rat_apply (v : n → ℚ) : (m.rat v : A.Lie s) = m.real (fun i => v i) := rfl

lemma int_apply (h : m.Integral) (v : n → ℤ) :
    (m.int h v : A.Lie s) = m.real (fun i => v i) := rfl

lemma rat_symm_apply (x : A.latticeQ s) (i : n) :
    (m.rat.symm x i : ℝ) = m.real.symm x i :=
  congrFun (m.real.eq_symm_apply.mpr (congrArg Subtype.val (m.rat.apply_symm_apply x))) i

lemma int_symm_apply (h : m.Integral) (x : A.lattice s) (i : n) :
    ((m.int h).symm x i : ℝ) = m.real.symm x i :=
  congrFun (m.real.eq_symm_apply.mpr (congrArg Subtype.val ((m.int h).apply_symm_apply x))) i

open Module

section
variable [Finite n]

def basisReal : Basis n ℝ (A.Lie s) := .ofEquivFun m.real.symm

lemma basisReal_equivFun :
    m.basisReal.equivFun = m.real.symm :=
  Basis.equivFun_ofEquivFun _

lemma basisReal_repr (x) (i : n) :
    m.basisReal.repr x i = m.real.symm x i :=
  Basis.ofEquivFun_repr_apply ..

lemma real_single [DecidableEq n] (i : n) :
    m.real (Pi.single i 1) = m.basisReal i := by
  rw [basisReal, Basis.coe_ofEquivFun]
  rfl

def basisRat : Basis n ℚ (A.latticeQ s) := .ofEquivFun m.rat.symm

lemma basisRat_equivFun :
    m.basisRat.equivFun = m.rat.symm :=
  Basis.equivFun_ofEquivFun _

lemma basisRat_repr (x) (i : n) :
    m.basisRat.repr x i = m.rat.symm x i :=
  Basis.ofEquivFun_repr_apply ..

lemma rat_single [DecidableEq n] (i : n) :
    m.rat (Pi.single i 1) = m.basisRat i := by
  rw [basisRat, Basis.coe_ofEquivFun]
  rfl

def basisInt (h : m.Integral) : Basis n ℤ (A.lattice s) := .ofEquivFun (m.int h).symm

lemma basisInt_equivFun (h : m.Integral) :
    (m.basisInt h).equivFun = (m.int h).symm :=
  Basis.equivFun_ofEquivFun _

lemma basisInt_repr (h : m.Integral) (x) (i : n) :
    (m.basisInt h).repr x i = (m.int h).symm x i :=
  Basis.ofEquivFun_repr_apply ..

lemma int_single [DecidableEq n] (h : m.Integral) (i : n) :
    (m.int h) (Pi.single i 1) = (m.basisInt h) i := by
  rw [basisInt, Basis.coe_ofEquivFun]
  rfl

@[simp] lemma coe_basisRat (i : n) :
    (m.basisRat i : A.Lie s) = m.basisReal i := by
  classical
  rw [← rat_single, ← real_single, rat_apply]
  congr 1
  ext j
  by_cases h : j = i <;> simp [h]

@[simp] lemma coe_basisInt (h : m.Integral) (i : n) :
    (m.basisInt h i : A.Lie s) = m.basisReal i := by
  classical
  rw [← int_single, ← real_single, int_apply]
  congr 1
  ext j
  by_cases h : j = i <;> simp [h]

end

lemma real_sum [Fintype n] (x : n → ℝ) :
    m.real x = ∑ i, x i • m.basisReal i := by
  simpa only [basisReal_equivFun, LinearEquiv.symm_apply_apply] using
    (m.basisReal.sum_equivFun (m.real x)).symm

lemma rat_sum [Fintype n] (x : n → ℚ) :
    m.rat x = ∑ i, x i • m.basisRat i := by
  simpa only [basisRat_equivFun, LinearEquiv.symm_apply_apply] using
    (m.basisRat.sum_equivFun (m.rat x)).symm

lemma int_sum [Fintype n] (h : m.Integral) (x : n → ℤ) :
    (m.int h) x = ∑ i, x i • (m.basisInt h) i := by
  simpa only [basisInt_equivFun, LinearEquiv.symm_apply_apply] using
    ((m.basisInt h).sum_equivFun ((m.int h) x)).symm

section
variable [Fintype n]

/-- Period map with complex coefficients. -/
def period : (n → ℂ) →ₗ[ℂ] A.Lie s :=
  ∑ i, (LinearMap.proj i).smulRight (m.basisReal i)

lemma period_sum (x : n → ℂ) :
    m.period x = ∑ i, x i • m.basisReal i := by
  rw [period, LinearMap.sum_apply]
  rfl

lemma period_real (x : n → ℝ) :
    m.period (fun i => x i) = m.real x := by
  rw [period_sum, real_sum]
  simp

lemma period_rat (x : n → ℚ) :
    m.period (fun i => x i) = m.rat x := by
  simpa only [Complex.ofReal_ratCast, rat_apply] using m.period_real (fun i => x i)

lemma period_int (h : m.Integral) (x : n → ℤ) :
    m.period (fun i => x i) = m.int h x := by
  simpa only [Complex.ofReal_intCast, int_apply] using m.period_real (fun i => x i)

lemma period_single [DecidableEq n] (i : n) :
    m.period (Pi.single i 1) = m.basisReal i := by
  simp [period_sum, Pi.single_apply]

open Classical in
/-- Complex structure on homology in marked coordinates. -/
def J : Matrix n n ℝ :=
  LinearMap.toMatrix'
    (m.real.symm.toLinearMap ∘ₗ
      (Complex.I • (LinearMap.id : _ →ₗ[ℂ] _)).restrictScalars ℝ ∘ₗ
      m.real.toLinearMap)

lemma i (v : n → ℝ) :
    m.real (m.J *ᵥ v) = Complex.I • m.real v := by
  classical
  rw [J, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

lemma i_symm (x : A.Lie s) :
    m.real.symm (Complex.I • x) = m.J *ᵥ m.real.symm x := by
  apply m.real.injective
  rw [i, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

lemma J_eq_iff (M : Matrix n n ℝ) :
    m.J = M ↔ ∀ v, m.real (M *ᵥ v) = Complex.I • m.real v :=
  Matrix.ext_iff_mulVec.trans <| forall_congr' fun v => by
    rw [← i, m.real.injective.eq_iff]
    exact eq_comm

lemma J_sq [DecidableEq n] : m.J * m.J = -1 := by
  refine Matrix.ext_iff_mulVec.mpr fun v => m.real.injective ?_
  rw [← mulVec_mulVec, i, i, smul_smul, Complex.I_mul_I, neg_one_smul,
    neg_mulVec, one_mulVec, map_neg]

omit [Fintype n] in
@[elab_as_elim] lemma reIm {p : (n → ℂ) → Prop}
    (h : ∀ x y : n → ℝ, p ((fun i => (x i : ℂ)) + Complex.I • (fun i => (y i : ℂ))))
    (z : n → ℂ) : p z := by
  let x : n → ℝ := Complex.re ∘ z
  let y : n → ℝ := Complex.im ∘ z
  convert h x y
  funext i
  simp [x, y, mul_comm Complex.I]

lemma period_split (x y : n → ℝ) :
    m.period ((fun i => (x i : ℂ)) + Complex.I • (fun i => (y i : ℂ))) =
      m.real (x + m.J *ᵥ y) := by
  rw [map_add, map_add, i, map_smul, period_real, period_real]

lemma ofReal_mulVec {k : Type*} (M : Matrix k n ℝ) (v : n → ℝ) :
    M.map Complex.ofReal *ᵥ (fun i => (v i : ℂ)) =
      fun i => ((M *ᵥ v) i : ℂ) :=
  (funext (Complex.ofRealHom.map_mulVec M v)).symm

lemma i_period (v : n → ℂ) :
    m.period (m.J.map Complex.ofReal *ᵥ v) = Complex.I • m.period v := by
  induction v using reIm with
  | _ x y =>
    rw [mulVec_add, mulVec_smul, ofReal_mulVec, ofReal_mulVec]
    simp only [map_add, map_smul, period_real, i, smul_add]

lemma period_eq_zero_iff {v : n → ℂ} :
    m.period v = 0 ↔ m.J.map Complex.ofReal *ᵥ v = (-Complex.I) • v := by
  constructor
  · classical
    induction v using reIm with
    | _ x y =>
      rw [period_split, (map_eq_zero_iff _ m.real.injective), add_eq_zero_iff_eq_neg]
      rintro rfl
      rw [mulVec_add, mulVec_smul, ofReal_mulVec, ofReal_mulVec, mulVec_neg, mulVec_mulVec,
        J_sq, neg_mulVec, one_mulVec, neg_neg, smul_add, smul_smul, neg_mul, Complex.I_mul_I,
        neg_neg, one_smul, add_comm]
      congr 1
      ext
      simp
  · intro h
    have e := m.i_period v
    rw [h, map_smul] at e
    by_contra hn
    have := smul_left_injective ℂ hn e
    exact Complex.I_ne_zero (neg_eq_self.mp this)

lemma period_ne {v : n → ℂ} (hv : v ≠ 0)
    (he : m.J.map Complex.ofReal *ᵥ v = Complex.I • v) :
    m.period v ≠ 0 := by
  rw [Ne, period_eq_zero_iff, he]
  intro e
  exact Complex.I_ne_zero (neg_eq_self.mp (smul_left_injective ℂ hv e.symm))

end

/-! ## Constructors -/

section

variable [Finite n]
  (e : (n → ℝ) ≃ₗ[ℝ] A.Lie s)
  (he : ∀ v, e v ∈ A.lattice s ↔ ∃ w : n → ℤ, (fun i => (w i : ℝ)) = v)

def ofIntegral : A.Mark s n where
  real := e
  mem v := by
    constructor
    · intro h
      obtain ⟨N, hN, h⟩ := mem_latticeQ.mp h
      rw [← map_nsmul, he] at h
      obtain ⟨w, hw⟩ := h
      refine ⟨fun i => w i / (N : ℚ), funext fun i => ?_⟩
      push_cast
      rw [div_eq_iff (by positivity), mul_comm]
      simpa using congrFun hw i
    · classical
      cases nonempty_fintype n
      rintro ⟨w, rfl⟩
      rw [← (Pi.basisFun ℝ n).sum_repr (fun i => (w i : ℝ)), map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, Pi.basisFun_repr, Pi.basisFun_apply, Rat.cast_smul_eq_qsmul]
      refine Submodule.smul_mem _ _ (lattice_le_latticeQ ((he _).mpr ?_))
      exact ⟨Pi.single i 1, funext fun j => by simp [Pi.single_apply]⟩

lemma ofIntegral_real : (ofIntegral e he).real = e := rfl
lemma ofIntegral_integral : (ofIntegral e he).Integral := he

end

section

variable [Finite n]

lemma basis_mem {V R : Type*} [AddCommGroup V] [Module ℝ V]
    [CommRing R] [Algebra R ℝ] [Module R V] [IsScalarTower R ℝ V]
    {L : Submodule R V} (b : Basis n ℝ V) (c : Basis n R L)
    (h : ∀ i, (c i : V) = b i) (v : n → ℝ) :
    b.equivFun.symm v ∈ L ↔ ∃ w : n → R, (fun i => algebraMap R ℝ (w i)) = v := by
  cases nonempty_fintype n
  have e (w : n → R) :
      b.equivFun.symm (fun i => algebraMap R ℝ (w i)) = c.equivFun.symm w := by
    simp only [Basis.equivFun_symm_apply, IsScalarTower.algebraMap_smul,
      Submodule.coe_sum, Submodule.coe_smul, h]
  constructor
  · intro hv
    refine ⟨c.equivFun ⟨_, hv⟩, b.equivFun.symm.injective ?_⟩
    rw [e, LinearEquiv.symm_apply_apply]
  · rintro ⟨w, rfl⟩
    rw [e]
    exact Subtype.property _

variable (b : Basis n ℝ (A.Lie s))

section
variable (c : Basis n ℚ (A.latticeQ s)) (h : ∀ i, (c i : A.Lie s) = b i)

def ofBasisRat : A.Mark s n :=
  ⟨b.equivFun.symm, basis_mem b c h⟩

lemma ofBasisRat_real : (ofBasisRat b c h).real = b.equivFun.symm := rfl
lemma ofBasisRat_basisReal : (ofBasisRat b c h).basisReal = b := by simp [basisReal, ofBasisRat_real]
lemma ofBasisRat_basisRat : (ofBasisRat b c h).basisRat = c := by
  ext : 2; simp [h, ofBasisRat_basisReal]

end

section
variable (c : Basis n ℤ (A.lattice s)) (h : ∀ i, (c i : A.Lie s) = b i)

def ofBasisInt : A.Mark s n := ofIntegral b.equivFun.symm (basis_mem b c h)

lemma ofBasisInt_integral : (ofBasisInt b c h).Integral := ofIntegral_integral _ _

lemma ofBasisInt_real : (ofBasisInt b c h).real = b.equivFun.symm := rfl
lemma ofBasisInt_basisReal : (ofBasisInt b c h).basisReal = b := by simp [basisReal, ofBasisInt_real]
lemma ofBasisInt_basisInt (hi) : (ofBasisInt b c h).basisInt hi = c := by
  ext : 2; simp [h, ofBasisInt_basisReal]

end
end

/-! ## Morphisms in coordinates -/

variable {T U : Scheme.{0}} {B : AGp T} {D : AGp U} {t : T.pt ℂ} {u : U.pt ℂ}
variable {n' n'' : Type*} (m' : B.Mark t n') {m'' : D.Mark u n''}

section
variable [Fintype n]

/-- Rational matrix representing the Lie map. -/
structure Rep (f : A.Lie s →ₗ[ℂ] B.Lie t) (P : Matrix n' n ℚ) : Prop where
  rat (v : n → ℚ) : f (m.rat v) = m'.rat (P *ᵥ v)

variable {m m'} {f f' : A.Lie s →ₗ[ℂ] B.Lie t} {P P' : Matrix n' n ℚ}

lemma Rep.latticeQ (h : m.Rep m' f P) {x} (hx : x ∈ A.latticeQ s) :
    f x ∈ B.latticeQ t := by
  obtain ⟨v, e⟩ := m.rat.surjective ⟨x, hx⟩
  rw [← (show (m.rat v).val = x from congrArg Subtype.val e), h.rat]
  exact Subtype.property _

lemma Rep.unique_matrix (h : m.Rep m' f P) (h' : m.Rep m' f P') : P = P' :=
  ext_iff_mulVec.mpr fun v =>
    m'.rat.injective (Subtype.ext ((h.rat v).symm.trans (h'.rat v)))

lemma rat_mulVec {K : Type*} [Field K] [CharZero K] (P : Matrix n' n ℚ) (v : n → ℚ) :
    P.map Rat.cast *ᵥ (fun i => (v i : K)) = fun i => ((P *ᵥ v) i : K) :=
  (funext ((Rat.castHom K).map_mulVec P v)).symm

private lemma ext_rat {K E : Type*} [Field K] [CharZero K] [AddCommMonoid E] [Module K E]
    (f g : (n → K) →ₗ[K] E)
    (h : ∀ v : n → ℚ, f (fun i => v i) = g (fun i => v i))
    (x : n → K) : f x = g x := by
  classical
  refine DFunLike.congr_fun ((Pi.basisFun K n).ext fun i => ?_) x
  have e : Pi.basisFun K n i = fun j => (((Pi.single i 1 : n → ℚ) j) : K) := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [e]; exact h _

lemma Rep.real (h : m.Rep m' f P) (v : n → ℝ) :
    f (m.real v) = m'.real (P.map Rat.cast *ᵥ v) := by
  refine ext_rat
    ((f.restrictScalars ℝ).comp m.real.toLinearMap)
    (m'.real.toLinearMap.comp (mulVecLin (P.map Rat.cast))) ?_ v
  intro x
  change f (m.real _) = m'.real (_ *ᵥ _)
  rw [rat_mulVec]
  exact h.rat x

lemma rep_iff_real :
    m.Rep m' f P ↔ ∀ v : n → ℝ, f (m.real v) = m'.real (P.map Rat.cast *ᵥ v) :=
  ⟨Rep.real, fun h => ⟨fun v => by rw [rat_apply, rat_apply, h, rat_mulVec]⟩⟩

lemma Rep.unique_f (h : m.Rep m' f P) (h' : m.Rep m' f' P) : f = f' := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := m.real.surjective x
  rw [h.real, h'.real]

lemma Rep.period [Fintype n'] (h : m.Rep m' f P) (v : n → ℂ) :
    f (m.period v) = m'.period (P.map Rat.cast *ᵥ v) := by
  refine ext_rat (f.comp m.period) (m'.period.comp (mulVecLin (P.map Rat.cast))) ?_ v
  intro x
  change f (m.period _) = m'.period (_ *ᵥ _)
  rw [rat_mulVec, period_rat, period_rat, h.rat]

lemma Rep.comm [Fintype n'] (h : m.Rep m' f P) :
    P.map Rat.cast * m.J = m'.J * P.map Rat.cast := by
  refine ext_iff_mulVec.mpr fun v => m'.real.injective ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← h.real, i, i, map_smul, h.real]

lemma rep_id [DecidableEq n] (m : A.Mark s n) :
    m.Rep m LinearMap.id 1 :=
  ⟨fun v => by rw [one_mulVec]; rfl⟩

lemma rep_zero (m : A.Mark s n) (m' : B.Mark t n') :
    m.Rep m' 0 0 := ⟨fun v => by simp⟩

lemma Rep.comp [Fintype n'] {g : B.Lie t →ₗ[ℂ] D.Lie u} {Q}
    (h' : m'.Rep m'' g Q) (h : m.Rep m' f P) : m.Rep m'' (g.comp f) (Q * P) :=
  ⟨fun v => by rw [LinearMap.comp_apply, h.rat, h'.rat, mulVec_mulVec]⟩

lemma Rep.add (h : m.Rep m' f P) (h' : m.Rep m' f' P') :
    m.Rep m' (f + f') (P + P') :=
  ⟨fun v => by simp only [LinearMap.add_apply, h.rat, h'.rat, add_mulVec, map_add]; rfl⟩

lemma Rep.smul (h : m.Rep m' f P) (c : ℚ) :
    m.Rep m' (c • f) (c • P) :=
  ⟨fun v => by rw [LinearMap.smul_apply, h.rat, smul_mulVec, map_smul]; rfl⟩

lemma Rep.nsmul (h : m.Rep m' f P) (c : ℕ) :
    m.Rep m' (c • f) (c • P) := by
  simpa only [Nat.cast_smul_eq_nsmul] using h.smul c

lemma Rep.zsmul (h : m.Rep m' f P) (c : ℤ) :
    m.Rep m' (c • f) (c • P) := by
  simpa only [Int.cast_smul_eq_zsmul] using h.smul c

lemma Rep.neg (h : m.Rep m' f P) : m.Rep m' (-f) (-P) := by
  simpa using h.smul (-1)

lemma Rep.sub (h : m.Rep m' f P) (h' : m.Rep m' f' P') : m.Rep m' (f - f') (P - P') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

variable (m m')

lemma exists_rep (hf : ∀ x ∈ A.latticeQ s, f x ∈ B.latticeQ t) :
    ∃ P, m.Rep m' f P := by
  classical
  let g : A.latticeQ s →ₗ[ℚ] B.latticeQ t := (f.restrictScalars ℚ).restrict hf
  refine ⟨LinearMap.toMatrix' (m'.rat.symm.toLinearMap ∘ₗ g ∘ₗ m.rat.toLinearMap),
    ⟨fun v => ?_⟩⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

lemma linear_of_map_I
    {V V' : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [Module ℝ V'] [IsScalarTower ℝ ℂ V']
    (f : V →ₗ[ℝ] V') (h : ∀ x, f (Complex.I • x) = Complex.I • f x)
    (c : ℂ) (x : V) : f (c • x) = c • f x := by
  rw [← Complex.re_add_im c]
  simp only [add_smul, mul_smul, show Complex.ofReal = algebraMap ℝ ℂ by rfl,
    IsScalarTower.algebraMap_smul, map_add, map_smul, h]

lemma exists_f [Fintype n']
    (h : P.map Rat.cast * m.J = m'.J * P.map Rat.cast) : ∃ f, m.Rep m' f P := by
  let g := m'.real.toLinearMap ∘ₗ mulVecLin (P.map Rat.cast) ∘ₗ m.real.symm.toLinearMap
  have hg (x) : g (Complex.I • x) = Complex.I • g x := by
    change m'.real (_ *ᵥ m.real.symm _) = _ • m'.real (_ *ᵥ m.real.symm _)
    rw [i_symm, mulVec_mulVec, h, ← mulVec_mulVec, i]
  refine ⟨{ g with map_smul' := linear_of_map_I g hg }, rep_iff_real.mpr fun v => ?_⟩
  change m'.real (_ *ᵥ m.real.symm _) = _
  rw [LinearEquiv.symm_apply_apply]

end

/-! ## Transport and re-marking -/

section

variable (e : A.Lie s ≃ₗ[ℂ] B.Lie t)
  (h : ∀ v, e v ∈ B.latticeQ t ↔ v ∈ A.latticeQ s)

def transport : B.Mark t n where
  real := m.real.trans (e.restrictScalars ℝ)
  mem v := (h _).trans (m.mem v)

lemma transport_real (v) :
    (m.transport e h).real v = e (m.real v) := rfl

lemma transport_integral_iff (he : ∀ v, e v ∈ B.lattice t ↔ v ∈ A.lattice s) :
    (m.transport e h).Integral ↔ m.Integral := by
  simp only [Integral, transport_real, he]

lemma rep_transport [Fintype n] [DecidableEq n] :
    m.Rep (m.transport e h) e.toLinearMap 1 :=
  ⟨fun v => by rw [one_mulVec]; rfl⟩

lemma transport_J [Fintype n] :
    (m.transport e h).J = m.J := by
  rw [J_eq_iff]
  intro v
  rw [transport_real, transport_real, i, map_smul]

end

lemma mul_eq_one_cast [Fintype n'] [DecidableEq n] {P : Matrix n n' ℚ} {Q : Matrix n' n ℚ}
    (hp : P * Q = 1) :
    P.map (Rat.cast : ℚ → ℝ) * Q.map (Rat.cast : ℚ → ℝ) = 1 := by
  rw [show (Rat.cast : ℚ → ℝ) = ⇑(Rat.castHom ℝ) from rfl, ← Matrix.map_mul, hp]
  exact Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)

section
variable [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
  (P : Matrix n n' ℚ) (Q : Matrix n' n ℚ) (hp : P * Q = 1) (hq : Q * P = 1)

/-- Change the marking by a rational matrix (acting on coordinates from
new to old). -/
def change : A.Mark s n' where
  real :=
    LinearEquiv.trans
      { mulVecLin (P.map Rat.cast) with
        invFun := (Q.map Rat.cast).mulVec
        left_inv := fun v => by
          change _ *ᵥ (_ *ᵥ _) = _
          rw [mulVec_mulVec, mul_eq_one_cast hq, one_mulVec]
        right_inv := fun v => by
          change _ *ᵥ (_ *ᵥ _) = _
          rw [mulVec_mulVec, mul_eq_one_cast hp, one_mulVec] }
      m.real
  mem v := (m.mem (P.map Rat.cast *ᵥ v)).trans (by
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Q *ᵥ w, ?_⟩
      rw [← rat_mulVec, hw, mulVec_mulVec, mul_eq_one_cast hq, one_mulVec]
    · rintro ⟨w, rfl⟩
      exact ⟨_, (rat_mulVec _ _).symm⟩)

lemma change_real (v) :
    (m.change P Q hp hq).real v = m.real (P.map Rat.cast *ᵥ v) := rfl

lemma change_rep :
    (m.change P Q hp hq).Rep m LinearMap.id P := rep_iff_real.mpr fun _ => rfl

lemma change_J_eq (M : Matrix n' n' ℝ)
    (h : P.map Rat.cast * M = m.J * P.map Rat.cast) :
    (m.change P Q hp hq).J = M := by
  apply (J_eq_iff _ _).mpr
  intro v
  rw [change_real, change_real, mulVec_mulVec, h, ← mulVec_mulVec, i]

end

end Mark

end OAI.NumberTheory.Transcendence.AGp

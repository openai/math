module

public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Sections on a finite cover

`A.reg` is the normalization over the affine line, `A.W n` the corresponding
global sections with pole bound n at infinity (using power-series points).
A frame is an `L.R`-basis giving a splitting: sections are uniquely polynomial
combinations with known degree bounds.
We use these notions in characteristic zero, so that tame Puiseux expansions suffice.
`Frame.regBasis` is the corresponding basis over the polynomial ring and
`Frame.WBasis` a monomial basis of `A.W n`. Their coordinates extract from
`Frame.coordPoly`. Existence of frames will be proved separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial Module
variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

abbrev emb : k[X] →ₐ[k] L.R := IsScalarTower.toAlgHom _ _ _

/-- Polynomials of bounded degree (allowing negative bounds). -/
def Bdd (n : ℤ) : Submodule k L.R :=
  (degreeLT k (n+1).toNat).map L.emb.toLinearMap

theorem mem_Bdd {n : ℤ} {a : L.R} :
    a ∈ L.Bdd n ↔
      ∃ p : k[X], (p ≠ 0 → (p.natDegree : ℤ) ≤ n) ∧ algebraMap k[X] L.R p = a := by
  apply exists_congr
  intro p
  apply and_congr_left'
  by_cases hp : p = 0
  · simp [hp]
  rw [SetLike.mem_coe, mem_degreeLT, degree_eq_natDegree hp, Nat.cast_lt, imp_iff_right hp]
  omega

@[simp] theorem algebraMap_mem_Bdd {n : ℤ} {p : k[X]} :
    algebraMap k[X] L.R p ∈ L.Bdd n ↔ (p ≠ 0 → (p.natDegree : ℤ) ≤ n) := by
  simp [L.mem_Bdd, L.injective.eq_iff]

theorem Bdd_mono : Monotone L.Bdd := fun _ _ h _ ha => by
  obtain ⟨p, hp, rfl⟩ := L.mem_Bdd.mp ha
  exact L.algebraMap_mem_Bdd.mpr fun e => (hp e).trans h

theorem Bdd_neg {n : ℤ} (hn : n < 0) : L.Bdd n = ⊥ := by
  refine le_bot_iff.mp fun a ha => ?_
  obtain ⟨p, hp, rfl⟩ := L.mem_Bdd.mp ha
  have : p = 0 := by_contra fun h => by specialize hp h; omega
  simp [this]

theorem mul_mem_Bdd {m n : ℤ} {a b : L.R} (ha : a ∈ L.Bdd m) (hb : b ∈ L.Bdd n) :
    a * b ∈ L.Bdd (m+n) := by
  obtain ⟨p, hp, rfl⟩ := L.mem_Bdd.mp ha
  obtain ⟨q, hq, rfl⟩ := L.mem_Bdd.mp hb
  rw [← map_mul, L.algebraMap_mem_Bdd]
  intro h
  specialize hp (left_ne_zero_of_mul h)
  specialize hq (right_ne_zero_of_mul h)
  have := natDegree_mul_le (p := p) (q := q)
  omega

theorem exists_poly :
    ∃ g, g ∘ₗ L.emb.toLinearMap = LinearMap.id :=
  L.emb.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr L.injective)

/-- Extract the polynomial (arbitrary linear extension elsewhere). -/
def poly : L.R →ₗ[k] k[X] := L.exists_poly.choose

@[simp] theorem poly_algebraMap (p : k[X]) :
    L.poly (algebraMap k[X] L.R p) = p :=
  DFunLike.congr_fun L.exists_poly.choose_spec p

theorem mem_Bdd_poly {n : ℤ} {a : L.R} :
    a ∈ L.Bdd n ↔ algebraMap k[X] L.R (L.poly a) = a ∧ L.poly a ∈ degreeLT k (n+1).toNat := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [show L.emb.toLinearMap p = algebraMap k[X] L.R p from rfl, L.poly_algebraMap]
    exact ⟨rfl,hp⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨_,h₂,h₁⟩

theorem algebraMap_poly {n : ℤ} {a : L.R} (h : a ∈ L.Bdd n) :
    algebraMap k[X] L.R (L.poly a) = a := (L.mem_Bdd_poly.mp h).1

theorem poly_degree {n : ℤ} {a : L.R} (h : a ∈ L.Bdd n) (ha : L.poly a ≠ 0) :
    ((L.poly a).natDegree : ℤ) ≤ n :=
  L.algebraMap_mem_Bdd.mp (by rw [L.algebraMap_poly h]; exact h) ha

end Line

namespace Cover

variable {L : Line k} (A : Cover L)

def reg : Subalgebra k[X] A := integralClosure k[X] A

theorem mem_reg {a : A} : a ∈ A.reg ↔ IsIntegral k[X] a := Iff.rfl

open HahnSeries
open scoped LaurentSeries

/-- Sections of the normalization with pole bound n at infinity.
For negative n, this means a required zero at infinity.
We test after ramifying (the order bound is multiplied by e upstairs). -/
def W (n : ℤ) : Submodule k A where
  carrier := {a | a ∈ A.reg ∧ ∀ (K : Type) [Field K] (ι : k →+* K) (e : ℕ+)
    (p : A.Pt ((HahnSeries.C : K →+* K⸨X⸩).comp ι)),
    A.z p = single (-(e : ℤ)) 1 → ((-n * e : ℤ) : WithTop ℤ) ≤ (p a).orderTop}
  zero_mem' := ⟨A.reg.zero_mem, by intros; rw [map_zero, orderTop_zero]; exact le_top⟩
  add_mem' := fun ha hb => ⟨A.reg.add_mem ha.1 hb.1, fun K _ ι e p hp => by
    rw [map_add]
    exact le_trans (le_min (ha.2 K ι e p hp) (hb.2 K ι e p hp)) min_orderTop_le_orderTop_add⟩
  smul_mem' := fun c _ ha =>
    ⟨(A.reg.restrictScalars k).smul_mem ha.1 c, fun K _ ι e p hp => by
      rw [Sol.map_smul, orderTop_mul]
      exact (ha.2 K ι e p hp).trans (le_add_of_nonneg_left orderTop_single_le)⟩

theorem W_mono : Monotone A.W := fun _ _ h _ ha =>
  ⟨ha.1, fun K _ ι e p hp => le_trans (WithTop.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))) (ha.2 K ι e p hp)⟩

variable {A} {m n : ℤ} {a b : A}

theorem mem_reg_of_mem_W (ha : a ∈ A.W n) : a ∈ A.reg := ha.1

theorem mul_mem_W (ha : a ∈ A.W m) (hb : b ∈ A.W n) : a*b ∈ A.W (m+n) :=
  ⟨A.reg.mul_mem ha.1 hb.1, fun K _ ι e p hp => by
    rw [map_mul, orderTop_mul, neg_add, add_mul, WithTop.coe_add]
    exact add_le_add (ha.2 K ι e p hp) (hb.2 K ι e p hp)⟩

variable (A)

theorem one_mem_W : (1 : A) ∈ A.W 0 :=
  ⟨A.reg.one_mem, by intros; simp⟩

theorem t_mem_W : A.t ∈ A.W 1 :=
  ⟨by rw [t_eq]; exact A.reg.algebraMap_mem _, fun K _ ι e p hp => by
    rw [← z, hp, orderTop_single one_ne_zero]
    simp⟩

theorem t_pow_mem_W (i : ℕ) : A.t^i ∈ A.W i := by
  induction i with
  | zero => simpa using A.one_mem_W
  | succ i ih => simpa [pow_succ] using mul_mem_W ih A.t_mem_W

theorem polynomial_mem_W {f : k[X]} (h : f ≠ 0 → (f.natDegree : ℤ) ≤ n) :
    algebraMap k[X] A f ∈ A.W n := by
  by_cases hf : f = 0
  · simp [hf]
  specialize h hf
  rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine (A.W n).sum_mem fun i hi => ?_
  rw [map_mul, map_pow, ← A.t_eq, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
  exact (A.W n).smul_mem _ (A.W_mono
    (show (i : ℤ) ≤ n by rw [Finset.mem_range] at hi; omega) (A.t_pow_mem_W i))

theorem algebraMap_mem_W {r : L.R} (hr : r ∈ L.Bdd n) :
    algebraMap L.R A r ∈ A.W n := by
  obtain ⟨f,h,rfl⟩ := L.mem_Bdd.mp hr
  rw [← IsScalarTower.algebraMap_apply]
  exact A.polynomial_mem_W h

variable {A}

theorem smul_mem_W {r : L.R} (hr : r ∈ L.Bdd m) (ha : a ∈ A.W n) :
    r • a ∈ A.W (m+n) := by
  rw [Algebra.smul_def]
  exact mul_mem_W (A.algebraMap_mem_W hr) ha

theorem map_mem_reg {B : Cover L} (f : A →ₐ[L.R] B) (ha : a ∈ A.reg) :
    f a ∈ B.reg := IsIntegral.map f ha

theorem map_mem_W {B : Cover L} (f : A →ₐ[L.R] B) (ha : a ∈ A.W n) :
    f a ∈ B.W n :=
  ⟨map_mem_reg f ha.1, fun K _ ι e p hp =>
    ha.2 K ι e (pull f p) (by simpa only [z_pull])⟩

variable (A)

/-- A basis splitting the normalization. -/
structure Frame (ι : Type) extends Basis ι L.R A where
  wt : ι → ℕ
  mem_reg_iff {a : A} :
    a ∈ A.reg ↔ ∀ i, ∃ p : k[X], algebraMap k[X] L.R p = toBasis.repr a i
  mem_W_iff {a : A} {n : ℤ} :
    a ∈ A.W n ↔ ∀ i, toBasis.repr a i ∈ L.Bdd (n - wt i)

namespace Frame

variable {A} {ι : Type} (F : A.Frame ι)

instance : CoeFun (A.Frame ι) (fun _ => ι → A) := ⟨fun F => F.toBasis⟩

@[simp] theorem coe_toBasis : ⇑F.toBasis = F := rfl

@[simp] theorem repr_self (i : ι) : F.repr (F i) = Finsupp.single i 1 := F.toBasis.repr_self _

theorem mem_W (i : ι) : F i ∈ A.W (F.wt i) := by
  refine F.mem_W_iff.mpr fun j => ?_
  by_cases hij : i = j
  · simp [hij, L.mem_Bdd]
    exact ⟨1, by simp⟩
  · simp [hij]

theorem mem_reg (i : ι) : F i ∈ A.reg := (F.mem_W i).1

/-- Polynomial coordinates (use only on regular elements). -/
def coordPoly (i : ι) : A →ₗ[k] k[X] :=
  L.poly ∘ₗ (F.coord i).restrictScalars k

theorem algebraMap_coordPoly (ha : a ∈ A.reg) (i : ι) :
    algebraMap k[X] L.R (F.coordPoly i a) = F.repr a i := by
  obtain ⟨p,h⟩ := F.mem_reg_iff.mp ha i
  change algebraMap k[X] L.R (L.poly (F.repr a i)) = _
  rw [← h, L.poly_algebraMap]

theorem coordPoly_mem (ha : a ∈ A.W n) (i : ι) :
    F.coordPoly i a ∈ degreeLT k (n - F.wt i + 1).toNat :=
  (L.mem_Bdd_poly.mp (F.mem_W_iff.mp ha i)).2

include F in
theorem W_neg (hn : n < 0) : A.W n = ⊥ := by
  refine le_bot_iff.mp fun a ha => ?_
  change a = 0
  apply F.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have := F.mem_W_iff.mp ha i
  rwa [L.Bdd_neg (by omega), Submodule.mem_bot] at this

theorem sum_coordPoly [Fintype ι] (ha : a ∈ A.reg) :
    ∑ i, F.coordPoly i a • F i = a := by
  simp_rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, F.algebraMap_coordPoly ha]
  exact F.toBasis.sum_repr _

theorem coordPoly_smul_self [DecidableEq ι] (p : k[X]) (i j : ι) :
    F.coordPoly i (p • F j) = if j = i then p else 0 := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  change L.poly (F.repr _ i) = _
  simp only [map_smul, repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split <;> simp

namespace BuildBasis
section
open scoped Classical
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [Finite ι] (b : ι → M) (c : M →ₗ[R] (ι → R))
  (hc : Function.Injective c) (h : ∀ i, c (b i) = Pi.single i 1)

include hc h

def basis : Basis ι R M :=
  Basis.ofEquivFun <| .ofBijective c ⟨hc, by
    let := Fintype.ofFinite ι
    intro v
    refine ⟨∑ i, v i • b i, ?_⟩
    simp only [map_sum, map_smul, h]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]⟩

theorem basis_repr (x : M) (i : ι) : (basis b c hc h).repr x i = c x i := by
  rw [← Basis.equivFun_apply, basis, Basis.equivFun_ofEquivFun]
  rfl

theorem basis_apply (i : ι) : basis b c hc h i = b i := by
  apply (basis b c hc h).repr.injective
  ext j
  rw [Basis.repr_self, Finsupp.single_apply, basis_repr, h, Pi.single_apply]
  rw [eq_comm (a := i)]

end
end BuildBasis

include F in theorem finiteIndex : Finite ι := Module.Finite.finite_basis F.toBasis

theorem coordPoly_injective {a b : A} (ha : a ∈ A.reg) (hb : b ∈ A.reg)
    (h : ∀ i, F.coordPoly i a = F.coordPoly i b) : a = b := by
  let := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [← F.sum_coordPoly ha, ← F.sum_coordPoly hb]
  simp_rw [h]

def regCoord : A.reg →ₗ[k[X]] (ι → k[X]) where
  toFun x i := F.coordPoly i x
  map_add' x y := funext fun i => map_add (F.coordPoly i) x.val y.val
  map_smul' p x := by
    ext i : 1
    change F.coordPoly i (p • (x:A)) = p * F.coordPoly i x
    apply L.injective
    rw [map_mul, F.algebraMap_coordPoly x.2, F.algebraMap_coordPoly (A.reg.smul_mem x.2 p)]
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R p (x:A), map_smul]
    rfl

def regBasis : Basis ι k[X] A.reg :=
  letI := F.finiteIndex
  BuildBasis.basis (fun i => ⟨F i, F.mem_reg i⟩) F.regCoord
    (fun x y h => Subtype.ext <| F.coordPoly_injective x.2 y.2 (congrFun h))
    (by
      classical
      intro i
      funext j
      change F.coordPoly j (F i) = _
      simpa [Pi.single_apply, eq_comm] using F.coordPoly_smul_self 1 j i)

@[simp] theorem regBasis_apply (i : ι) : (F.regBasis i : A) = F i := by
  let := F.finiteIndex
  erw [regBasis, BuildBasis.basis_apply]

theorem regBasis_repr (x : A.reg) (i : ι) :
    F.regBasis.repr x i = F.coordPoly i x := by
  let := F.finiteIndex
  erw [regBasis, BuildBasis.basis_repr]

variable (n)

abbrev WIdx := Σ i : ι, Fin (n - F.wt i + 1).toNat

def WVec (s : F.WIdx n) : A.W n :=
  ⟨A.t ^ (s.2 : ℕ) * F s.1, by
    have h := s.2.isLt
    exact A.W_mono (show (s.2.val : ℤ) + F.wt s.1 ≤ n by omega)
      (mul_mem_W (A.t_pow_mem_W _) (F.mem_W _))⟩

def WCoord : A.W n →ₗ[k] (F.WIdx n → k) :=
  LinearMap.pi fun s =>
    (Polynomial.lcoeff k s.2 ∘ₗ F.coordPoly s.1) ∘ₗ (A.W n).subtype

theorem WCoord_injective : Function.Injective (F.WCoord n) := by
  intro a b h
  refine Subtype.ext (F.coordPoly_injective a.property.1 b.property.1 fun i => ?_)
  ext j
  by_cases hj : j < (n - F.wt i + 1).toNat
  · exact congrFun h ⟨i,j,hj⟩
  have hzero (a : A.W n) : (F.coordPoly i a).coeff j = 0 :=
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp (F.coordPoly_mem a.2 i))
      (Nat.cast_le.mpr (not_lt.mp hj)))
  rw [hzero, hzero]

open scoped Classical in
theorem WCoord_WVec (s : F.WIdx n) :
    F.WCoord n (F.WVec n s) = Pi.single s 1 := by
  rcases s with ⟨i,j⟩
  funext ⟨i',j'⟩
  change (F.coordPoly i' (A.t ^ (j : ℕ) * F i)).coeff j' = _
  rw [A.t_eq, ← map_pow, ← Algebra.smul_def, F.coordPoly_smul_self]
  by_cases h : i = i'
  · subst i'
    simp [coeff_X_pow, Pi.single_apply, Fin.ext_iff]
  · simp [h, Ne.symm h]

def WBasis : Basis (F.WIdx n) k (A.W n) :=
  letI := F.finiteIndex
  BuildBasis.basis (F.WVec n) _ (F.WCoord_injective n) fun s => by
    rw [F.WCoord_WVec]
    funext i
    simp only [Pi.single_apply]
    congr

@[simp] theorem WBasis_apply (s : F.WIdx n) :
    (F.WBasis n s : A) = A.t ^ (s.2 : ℕ) * F s.1 := by
  let := F.finiteIndex
  rw [WBasis, BuildBasis.basis_apply]
  rfl

theorem WBasis_repr (a : A.W n) (s : F.WIdx n) :
    (F.WBasis n).repr a s = (F.coordPoly s.1 a).coeff s.2 := by
  let := F.finiteIndex
  rw [WBasis, BuildBasis.basis_repr]
  rfl

include F in theorem finite_W : Module.Finite k (A.W n) :=
  letI := F.finiteIndex
  Module.Finite.of_basis (F.WBasis n)

theorem finrank_W [Fintype ι] :
    finrank k (A.W n) = ∑ i, (n - F.wt i + 1).toNat := by
  rw [finrank_eq_card_basis (F.WBasis n)]
  simp [WIdx]

variable {κ : Type}

def reindex (e : ι ≃ κ) : A.Frame κ where
  toBasis := F.toBasis.reindex e
  wt i := F.wt (e.symm i)
  mem_reg_iff := by
    intro a
    rw [F.mem_reg_iff, ← e.forall_congr_right]
    simp
  mem_W_iff := by
    intro a n
    rw [F.mem_W_iff, ← e.forall_congr_right]
    simp

@[simp] theorem reindex_toBasis (e : ι ≃ κ) :
    (F.reindex e).toBasis = F.toBasis.reindex e := rfl

@[simp] theorem reindex_apply (e : ι ≃ κ) (j : κ) : F.reindex e j = F (e.symm j) :=
  F.toBasis.reindex_apply e j

@[simp] theorem reindex_wt (e : ι ≃ κ) (j : κ) :
    (F.reindex e).wt j = F.wt (e.symm j) := rfl

variable {n}

include F in
theorem mul_mem_W_iff {p : k[X]} (hp : p ≠ 0) (ha : a ∈ A.reg) :
    algebraMap k[X] A p * a ∈ A.W n ↔ a ∈ A.W (n - p.natDegree) := by
  rw [F.mem_W_iff, F.mem_W_iff]
  apply forall_congr'
  intro i
  obtain ⟨f,hf⟩ := F.mem_reg_iff.mp ha i
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, ← Algebra.smul_def,
    map_smul, Finsupp.smul_apply, smul_eq_mul, ← hf, ← map_mul,
    L.algebraMap_mem_Bdd, L.algebraMap_mem_Bdd]
  by_cases h : f = 0
  · simp [h]
  rw [imp_iff_right (mul_ne_zero hp h), imp_iff_right h, natDegree_mul hp h]
  omega

include F in
theorem mem_reg_iff_exists_mem_W : a ∈ A.reg ↔ ∃ n, a ∈ A.W n := by
  constructor
  · intro ha
    let := F.finiteIndex
    choose p hp using F.mem_reg_iff.mp ha
    obtain ⟨n, hn⟩ := (Set.finite_range (fun i => (p i).natDegree + F.wt i)).bddAbove
    refine ⟨n, F.mem_W_iff.mpr fun i => ?_⟩
    have : (p i).natDegree + F.wt i ≤ n := hn ⟨i,rfl⟩
    rw [← hp i, L.algebraMap_mem_Bdd]
    omega
  · rintro ⟨n,h⟩
    exact h.1

theorem ext {F G : A.Frame ι} (h : ∀ i, F i = G i) (hw : ∀ i, F.wt i = G.wt i) : F = G := by
  have hb : F.toBasis = G.toBasis := DFunLike.ext _ _ h
  have ht := funext hw
  cases F
  cases G
  cases hb
  cases ht
  rfl

end Frame
end Cover

end OAI.NumberTheory.Transcendence.Curves

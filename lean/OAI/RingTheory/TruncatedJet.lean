module

public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Truncated jets over a commutative ring

The ring of multivariate Taylor polynomials modulo order r + 1 has
coefficient, evaluation and truncation maps. The construction generalizes
the complex jet algebra used for mixed Tate periods to arbitrary coefficient
rings.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence

namespace OAI.RingTheory

/-- Taylor polynomials modulo order `r+1` in variables indexed by `ι`. -/
def Jet (ι : Type*) (r : ℕ) (R : Type*) [CommRing R] :=
  MvPolynomial ι R ⧸ (MvPolynomial.idealOfVars ι R ^ (r+1))

namespace Jet

variable {ι κ : Type*} {r s : ℕ}
variable {R S : Type*} [CommRing R] [CommRing S]

section Instances
variable {A : Type*} [CommSemiring A] [Algebra A R]

local notation "Q" => MvPolynomial ι R ⧸ (MvPolynomial.idealOfVars ι R ^ (r+1))

/-- Wrapper keeps the scalar action recognizable as an endofunction on jets,
and the wrapper itself doesn't mention the scalar ring (e.g., when
restricting scalars). -/
def wrapEndo (f : Q → Q) : Jet ι r R → Jet ι r R := f

instance : SMul A (Jet ι r R) :=
  ⟨fun a => wrapEndo (a • ·)⟩

/-- Shared constant-embedding function for the instances. -/
def embed (x : R) : Jet ι r R :=
  algebraMap R Q x

instance : CommRing (Jet ι r R) :=
  { (inferInstanceAs (CommRing Q) : CommRing (Jet ι r R)) with
    nsmul := (· • ·)
    zsmul := (· • ·)
    natCast := fun n => embed (n : R)
    intCast := fun n => embed (n : R) }

instance : Algebra A (Jet ι r R) :=
  { (inferInstanceAs (Algebra A Q) : Algebra A (Jet ι r R)) with
    toSMul := inferInstance
    algebraMap :=
      { (algebraMap A Q : A →+* Jet ι r R) with
        toFun := fun a => embed (algebraMap A R a) } }

instance {B : Type*} [CommSemiring B] [Algebra A B] [Algebra B R] [IsScalarTower A B R] :
    IsScalarTower A B (Jet ι r R) :=
  inferInstanceAs (IsScalarTower A B Q)

end Instances

/-! ## Constructors and coefficients -/

def mk (r : ℕ) : MvPolynomial ι R →ₐ[R] Jet ι r R :=
  Ideal.Quotient.mkₐ R _

def X (r : ℕ) (i : ι) : Jet ι r R :=
  mk r (MvPolynomial.X i)

theorem mk_surjective (r : ℕ) : Function.Surjective (mk (ι := ι) (R := R) r) :=
  Ideal.Quotient.mkₐ_surjective _ _

@[simp] theorem mk_X (i : ι) : mk r (MvPolynomial.X i) = (X r i : Jet ι r R) := rfl

@[simp] theorem mk_C (c : R) :
    mk r (MvPolynomial.C c) = algebraMap R (Jet ι r R) c :=
  (mk _).commutes _

theorem mk_eq_zero {p : MvPolynomial ι R} :
    mk r p = 0 ↔ ∀ d : ι →₀ ℕ, d.degree ≤ r → p.coeff d = 0 := by
  refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
  simp only [MvPolynomial.mem_pow_idealOfVars_iff', Nat.lt_succ_iff]

theorem idealOfVars_pow_le_ker_lcoeff {d : ι →₀ ℕ} (hd : d.degree ≤ r) :
    ((MvPolynomial.idealOfVars ι R ^ (r + 1)).restrictScalars R) ≤
      (MvPolynomial.lcoeff R d).ker := by
  intro p hp
  exact LinearMap.mem_ker.mpr
    ((MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp d (Nat.lt_succ_iff.mpr hd))

def coeff (d : ι →₀ ℕ) : Jet ι r R →ₗ[R] R :=
  if hd : d.degree ≤ r then
    ((MvPolynomial.idealOfVars ι R ^ (r + 1)).restrictScalars R).liftQ (MvPolynomial.lcoeff R d)
      (idealOfVars_pow_le_ker_lcoeff hd)
  else 0

theorem coeff_mk {d : ι →₀ ℕ} (hd : d.degree ≤ r) (p : MvPolynomial ι R) :
    coeff d (mk r p) = p.coeff d := by
  unfold coeff
  erw [dite_eq_left hd]
  rfl

theorem coeff_eq_zero {d : ι →₀ ℕ} (hd : ¬d.degree ≤ r) (z : Jet ι r R) :
    coeff d z = 0 := by
  unfold coeff
  erw [dite_eq_right hd]
  rfl

@[ext] theorem ext {x y : Jet ι r R}
    (h : ∀ d : ι →₀ ℕ, d.degree ≤ r → coeff d x = coeff d y) : x = y := by
  obtain ⟨p,rfl⟩ := mk_surjective r x
  obtain ⟨q,rfl⟩ := mk_surjective r y
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]
  intro d hd
  simpa [coeff_mk hd, sub_eq_zero] using h d hd

def constant : Jet ι r R →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval 0) (by
    intro p hp
    rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_zero]
    exact (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp 0 (by simp))

@[simp] theorem constant_mk (p : MvPolynomial ι R) :
    constant (mk r p) = MvPolynomial.constantCoeff p := by
  change MvPolynomial.aeval 0 p = _
  simp

@[simp] theorem constant_X (i : ι) :
    constant (X r i : Jet ι r R) = 0 := by simp [X, -mk_X]

@[simp] theorem coeff_zero (z : Jet ι r R) :
    coeff 0 z = constant z := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  rw [coeff_mk (by simp), constant_mk]; rfl

instance [Nontrivial R] : Nontrivial (Jet ι r R) := constant.toRingHom.domain_nontrivial

theorem coeff_mul [DecidableEq ι] {d : ι →₀ ℕ} (hd : d.degree ≤ r) (z w : Jet ι r R) :
    coeff d (z*w) = ∑ p ∈ Finset.antidiagonal d, coeff p.1 z * coeff p.2 w := by
  obtain ⟨f,rfl⟩ := mk_surjective r z
  obtain ⟨g,rfl⟩ := mk_surjective r w
  rw [← map_mul, coeff_mk hd]
  refine (MvPolynomial.coeff_mul f g d).trans ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, map_add] at hd
  rw [coeff_mk (by omega), coeff_mk (by omega)]

theorem mk_eq_aeval : mk r = MvPolynomial.aeval (X (ι := ι) (R := R) r) := by
  ext; simp

@[ext] theorem hom_ext {A : Type*} [CommRing A] [Algebra R A]
    {f g : Jet ι r R →ₐ[R] A}
    (h : ∀ i, f (X r i) = g (X r i)) : f = g := by
  have : f.comp (mk r) = g.comp (mk r) := by ext i; exact h i
  apply DFunLike.ext
  intro x
  obtain ⟨p,rfl⟩ := mk_surjective r x
  exact DFunLike.congr_fun this p

theorem constant_zero_injective : Function.Injective (constant (ι := ι) (R := R) (r := 0)) := by
  intro x y h
  ext d hd
  rwa [d.degree_eq_zero_iff.mp (by omega), coeff_zero, coeff_zero]

/-! ## Nilpotence -/

theorem ker_constant_pow :
    RingHom.ker (constant (ι := ι) (R := R) (r := r)) ^ (r+1) = ⊥ := by
  have h : RingHom.ker constant ≤ (MvPolynomial.idealOfVars ι R).map (mk r) := by
    intro z hz
    obtain ⟨p,rfl⟩ := mk_surjective r z
    rw [RingHom.mem_ker, constant_mk] at hz
    apply Ideal.mem_map_of_mem
    rw [← pow_one (MvPolynomial.idealOfVars ι R), MvPolynomial.mem_pow_idealOfVars_iff']
    intro d hd
    rw [(d.degree_eq_zero_iff).mp (by omega)]
    exact hz
  refine bot_unique ((Ideal.pow_right_mono h _).trans ?_)
  rw [← Ideal.map_pow, le_bot_iff, Ideal.map_eq_bot_iff_le_ker]
  exact fun p hp => RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hp)

theorem pow_eq_zero {z : Jet ι r R} (hz : constant z = 0) : z^(r+1) = 0 := by
  have h : z ∈ RingHom.ker constant := hz
  simpa [ker_constant_pow] using Ideal.pow_mem_pow h (r+1)

theorem isNilpotent {z : Jet ι r R} (hz : constant z = 0) : IsNilpotent z :=
  ⟨_, pow_eq_zero hz⟩

instance : IsLocalHom (constant (ι := ι) (R := R) (r := r)) := by
  constructor
  intro z h
  have hnil : IsNilpotent (z - algebraMap R _ (constant z)) := isNilpotent (by simp)
  have := hnil.isUnit_add_right_of_commute (h.map (algebraMap R _)) (Commute.all _ _)
  rwa [sub_add_cancel] at this

theorem isUnit_iff {z : Jet ι r R} : IsUnit z ↔ IsUnit (constant z) :=
  (isUnit_map_iff constant _).symm

/-! ## Evaluation, substitution and truncation -/

def eval {A : Type*} [CommRing A] [Algebra R A] {I : Ideal A}
    (hI : I ^ (r+1) = ⊥) (x : ι → A) (hx : ∀ i, x i ∈ I) :
    Jet ι r R →ₐ[R] A :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x) (by
    have h : (MvPolynomial.idealOfVars ι R).map (MvPolynomial.aeval x) ≤ I :=
      Ideal.map_le_iff_le_comap.mpr <| Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun i => by
        change MvPolynomial.aeval x (MvPolynomial.X i) ∈ I
        simpa using hx i
    have := Ideal.pow_right_mono h (r+1)
    rw [hI, ← Ideal.map_pow, le_bot_iff, Ideal.map_eq_bot_iff_le_ker] at this
    exact fun _ hp => this hp)

@[simp] theorem eval_mk {A : Type*} [CommRing A] [Algebra R A] {I : Ideal A}
    (hI : I ^ (r+1) = ⊥) (x : ι → A) (hx : ∀ i, x i ∈ I) (p : MvPolynomial ι R) :
    eval hI x hx (mk r p) = MvPolynomial.aeval x p := rfl

def subst (x : ι → Jet κ r R) (hx : ∀ i, constant (x i) = 0) :
    Jet ι r R →ₐ[R] Jet κ r R :=
  eval ker_constant_pow x hx

@[simp] theorem subst_mk (x : ι → Jet κ r R) (hx) (p : MvPolynomial ι R) :
    subst x hx (mk r p) = MvPolynomial.aeval x p :=
  eval_mk _ _ _ _

@[simp] theorem subst_X (x : ι → Jet κ r R) (hx) (i : ι) :
    subst x hx (X r i) = x i := by rw [← mk_X, subst_mk, MvPolynomial.aeval_X]

def rename (f : ι → κ) : Jet ι r R →ₐ[R] Jet κ r R :=
  subst (fun i => X r (f i)) fun _ => constant_X _

@[simp] theorem rename_X (f : ι → κ) (i : ι) :
    rename f (X r i) = (X r (f i) : Jet κ r R) := subst_X ..

def trunc {s : ℕ} (h : s ≤ r) : Jet ι r R →ₐ[R] Jet ι s R :=
  Ideal.Quotient.liftₐ _ (mk s) fun _ hp => mk_eq_zero.mpr fun d hd =>
    (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp d (Nat.lt_succ_iff.mpr (hd.trans h))

@[simp] theorem trunc_mk {s : ℕ} (h : s ≤ r) (p : MvPolynomial ι R) :
    trunc h (mk r p) = mk s p := rfl

@[simp] theorem trunc_X (h : s ≤ r) (i : ι) : trunc h (X r i) = (X s i : Jet ι s R) := rfl

theorem coeff_trunc (h : s ≤ r) {d : ι →₀ ℕ} (hd : d.degree ≤ s) (z : Jet ι r R) :
    coeff d (trunc h z) = coeff d z := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  rw [trunc_mk, coeff_mk hd, coeff_mk (hd.trans h)]

@[simp] theorem constant_trunc (h : s ≤ r) (z : Jet ι r R) : constant (trunc h z) = constant z := by
  rw [← coeff_zero, ← coeff_zero z, coeff_trunc h (by simp)]

@[simp] theorem trunc_refl (z : Jet ι r R) : trunc le_rfl z = z := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  exact trunc_mk le_rfl p

theorem trunc_trunc {t : ℕ} (h₁ : t ≤ s) (h₂ : s ≤ r) (z : Jet ι r R) :
    trunc h₁ (trunc h₂ z) = trunc (h₁.trans h₂) z := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  rw [trunc_mk, trunc_mk, trunc_mk]

section
variable (x : ι → Jet κ r R) (hx : ∀ i, constant (x i) = 0)

@[simp] theorem constant_subst (z : Jet ι r R) :
    constant (subst x hx z) = constant z := by
  have : constant.comp (subst x hx) = constant := hom_ext (by simp [hx])
  exact DFunLike.congr_fun this z

theorem trunc_subst (h : s ≤ r) (z : Jet ι r R) :
    trunc h (subst x hx z) =
      subst (fun i => trunc h (x i)) (fun i => by simp [hx]) (trunc h z) := by
  let S := subst (fun i => trunc h (x i)) (fun i => by simp [hx])
  have : (trunc h).comp (subst x hx) = S.comp (trunc h) :=
    hom_ext (by simp [S])
  exact DFunLike.congr_fun this z

end

@[simp] theorem constant_rename (f : ι → κ) (z : Jet ι r R) :
    constant (rename f z) = constant z :=
  constant_subst ..

@[simp] theorem rename_mk (f : ι → κ) (p : MvPolynomial ι R) :
    rename f (mk r p) = mk r (MvPolynomial.rename f p) := by
  have : (rename f).comp (mk r) =
      (mk r).comp (MvPolynomial.rename (R := R) f) := by
    ext; simp
  exact DFunLike.congr_fun this p

theorem trunc_rename (h : s ≤ r) (f : ι → κ) (z : Jet ι r R) :
    trunc h (rename f z) = rename f (trunc h z) :=
  trunc_subst _ _ h z

/-! ## Coefficient vectors and representatives -/

open PolyAction

def vec : Jet ι r R →ₗ[R] (Mon ι r → R) := LinearMap.pi fun d => coeff d.val

theorem vec_apply (z : Jet ι r R) (d : Mon ι r) :
    vec z d = coeff d.val z := rfl

theorem vec_injective : Function.Injective (vec (ι := ι) (r := r) (R := R)) :=
  fun _ _ h => ext fun d hd => congrFun h ⟨d,hd⟩

theorem vec_mk (p : MvPolynomial ι R) :
    vec (mk r p) = coeffVec r p :=
  funext fun d => coeff_mk d.le p

section
variable [Finite ι]

@[simp] theorem vec_mk_fromCoeffs (c : Mon ι r → R) :
    vec (mk r (fromCoeffs c)) = c := by
  rw [vec_mk, coeffVec_fromCoeffs]

def repr : Jet ι r R →ₗ[R] MvPolynomial ι R :=
  fromCoeffs.comp vec

@[simp] theorem mk_repr (z : Jet ι r R) :
    mk r (repr z) = z :=
  vec_injective (vec_mk_fromCoeffs _)

theorem repr_mk {p : MvPolynomial ι R} (h : p.totalDegree ≤ r) :
    repr (mk r p) = p := by
  simp only [repr, LinearMap.comp_apply, vec_mk, fromCoeffs_coeffVec h]

theorem totalDegree_repr (z : Jet ι r R) : (repr z).totalDegree ≤ r :=
  totalDegree_fromCoeffs _

@[simp] theorem coeff_repr (z : Jet ι r R) (d : ι →₀ ℕ) :
    (repr z).coeff d = coeff d z := by
  by_cases hd : d.degree ≤ r
  · rw [← coeff_mk hd, mk_repr]
  · rw [coeff_eq_zero hd]
    exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      (lt_of_le_of_lt (totalDegree_repr z) (lt_of_not_ge hd))

@[simp] theorem mk_fromCoeffs_vec (z : Jet ι r R) :
    mk r (fromCoeffs (vec z)) = z :=
  mk_repr _

theorem vec_bijective : Function.Bijective (vec (ι := ι) (r := r) (R := R)) :=
  ⟨vec_injective, fun c => ⟨_, vec_mk_fromCoeffs c⟩⟩

def linearEquiv : Jet ι r R ≃ₗ[R] (Mon ι r → R) where
  __ := vec
  invFun c := mk r (fromCoeffs c)
  left_inv := mk_fromCoeffs_vec
  right_inv := vec_mk_fromCoeffs

theorem linearEquiv_apply (z : Jet ι r R) : linearEquiv z = vec z := rfl

theorem linearEquiv_symm_apply (c : Mon ι r → R) :
    linearEquiv.symm c = mk r (fromCoeffs c) := rfl

instance : Module.Finite R (Jet ι r R) :=
  Module.Finite.equiv linearEquiv.symm

end

/-! ## Functoriality in coefficients -/

variable (f : R →+* S)

def map : Jet ι r R →+* Jet ι r S :=
  Ideal.Quotient.lift _ ((mk r).toRingHom.comp (MvPolynomial.map f)) (by
    intro p hp
    refine mk_eq_zero.mpr fun d hd => ?_
    have hcoeff := (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp d (Nat.lt_succ_iff.mpr hd)
    exact (MvPolynomial.coeff_map f p d).trans ((congrArg f hcoeff).trans (map_zero f)))

theorem map_mk (p : MvPolynomial ι R) :
    map f (mk r p) = mk r (MvPolynomial.map f p) := rfl

@[simp] theorem coeff_map (d : ι →₀ ℕ) (z : Jet ι r R) :
    coeff d (map f z) = f (coeff d z) := by
  by_cases hd : d.degree ≤ r
  · obtain ⟨p,rfl⟩ := mk_surjective r z
    rw [map_mk, coeff_mk hd, coeff_mk hd]
    exact MvPolynomial.coeff_map f p d
  · rw [coeff_eq_zero hd, coeff_eq_zero hd, map_zero]

@[simp] theorem constant_map (z : Jet ι r R) :
    constant (map f z) = f (constant z) := by
  rw [← coeff_zero, coeff_map, coeff_zero]

@[simp] theorem map_X (i : ι) : map f (X r i) = X r i := by
  rw [← mk_X, map_mk]
  simp

@[simp] theorem map_algebraMap (c : R) :
    map f (algebraMap R (Jet ι r R) c) = algebraMap S _ (f c) := by
  rw [← mk_C, map_mk]
  simp

theorem map_smul_coeff (c : R) (z : Jet ι r R) :
    map f (c • z) = f c • map f z := by
  rw [Algebra.smul_def, map_mul, map_algebraMap, Algebra.smul_def]

theorem repr_map [Finite ι] (z : Jet ι r R) :
    repr (map f z) = MvPolynomial.map f (repr z) := by
  ext
  simp [MvPolynomial.coeff_map]

theorem map_algHom (p : Jet ι r R →ₐ[R] Jet κ s R)
    (q : Jet ι r S →ₐ[S] Jet κ s S)
    (h : ∀ i, map f (p (X r i)) = q (X r i)) (z : Jet ι r R) :
    map f (p z) = q (map f z) := by
  obtain ⟨u,rfl⟩ := mk_surjective r z
  induction u using MvPolynomial.induction_on with
  | C => simp
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X _ i a => simp only [map_mul, mk_X, a, map_X, h]

theorem map_trunc (h : s ≤ r) (z : Jet ι r R) :
    map f (trunc h z) = trunc h (map f z) :=
  map_algHom f _ _ (by simp) z

theorem map_rename (v : ι → κ) (z : Jet ι r R) :
    map f (rename v z) = rename v (map f z) :=
  map_algHom f _ _ (by simp) z

theorem map_subst (u : ι → Jet κ r R) (hu : ∀ i, constant (u i) = 0) (z : Jet ι r R) :
    map f (subst u hu z) = subst (fun i => map f (u i)) (by simp [hu]) (map f z) :=
  map_algHom f _ _ (by simp) z

/-! ## Exponential coordinate -/

variable [Algebra ℚ R]

/-- Formal exponential coordinate with scale `τ` and initial value `x i`. -/
def expCoordinate (r : ℕ) (τ : R) (x : ι → R) (i : ι) : Jet ι r R :=
  x i • IsNilpotent.exp (τ • X r i)

theorem exp_eq_sum {z : Jet ι r R} (hz : constant z = 0) :
    IsNilpotent.exp z =
      ∑ i ∈ Finset.range (r+1), (i.factorial : ℚ)⁻¹ • z ^ i :=
  IsNilpotent.exp_eq_sum (pow_eq_zero hz)

theorem algHom_expCoordinate {A : Type*} [CommRing A] [Algebra R A] [Algebra ℚ A]
    (p : Jet ι r R →ₐ[R] A) (τ : R) (x : ι → R) (i : ι) :
    p (expCoordinate r τ x i) = x i • IsNilpotent.exp (τ • p (X r i)) := by
  rw [expCoordinate, map_smul, (isNilpotent (by simp)).map_exp, map_smul]

@[simp] theorem constant_expCoordinate (τ : R) (x : ι → R) (i : ι) :
    constant (expCoordinate r τ x i) = x i := by
  simp [algHom_expCoordinate]

@[simp] theorem trunc_expCoordinate (h : s ≤ r) (τ : R) (x : ι → R) (i : ι) :
    trunc h (expCoordinate r τ x i) = expCoordinate s τ x i := by
  rw [algHom_expCoordinate, trunc_X, expCoordinate]

theorem rename_expCoordinate (v : ι → κ) (τ : R) (x : κ → R) (i : ι) :
    rename v (expCoordinate r τ (fun i => x (v i)) i) = expCoordinate r τ x (v i) := by
  rw [algHom_expCoordinate, rename_X, expCoordinate]

theorem map_expCoordinate [Algebra ℚ S] (τ : R) (x : ι → R) (i : ι) :
    map f (expCoordinate r τ x i) = expCoordinate r (f τ) (fun j => f (x j)) i := by
  rw [expCoordinate, map_smul_coeff, (isNilpotent (by simp)).map_exp, map_smul_coeff, map_X, expCoordinate]

end Jet

end OAI.RingTheory

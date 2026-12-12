module

public import OAI.NumberTheory.Transcendence.AffineSol
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Smooth.Flat

/-!
# Diagonal duality and integral coordinates

For a finite étale algebra and a linear functional, write the functional
as the trace pairing against a distinguished element. We want the
formula on geometric fibers, i.e. directly as a sum over points, without
any module freeness requirement (for the free case see
`Curves/Cover/Splitting`).

Then, coordinates on the normalization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost

open TensorProduct

section

open Algebra.FormallyUnramified

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.Etale R S]

/-- Integral trace-kernel duality via the diagonal. -/
def shadow (f : S →ₗ[R] R) : S :=
  TensorProduct.rid R S (f.lTensor S (elem R S))

variable {K : Type} [Field K]

omit [Algebra.Etale R S] in
lemma finite_sol [Module.Finite R S] (σ : R →+* K) : Finite (Sol σ S) := by
  let := σ.toAlgebra
  exact Finite.of_equiv (S →ₐ[R] K) Sol.equivAlgHom.symm

namespace Diag

section
variable [Algebra R K]

local notation "F" => Sol (algebraMap R K) S

def pair (h k : F) : S ⊗[R] S →ₐ[R] K :=
  Algebra.TensorProduct.lift (Sol.equivAlgHom h) (Sol.equivAlgHom k)
    (fun _ _ => Commute.all _ _)

omit [Algebra.Etale R S] in
lemma pair_tmul (h k : F) (x y : S) : pair h k (x ⊗ₜ y) = h x * k y :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

open Classical in
lemma delta (h k : F) : pair h k (elem R S) = if h = k then 1 else 0 := by
  split
  · subst k
    have eq (t) : pair h h t = h (Algebra.TensorProduct.lmul' R t) := by
      induction t with
      | tmul x y => simp [pair_tmul]
      | add _ _ ih ik => simp [ih, ik]
    rw [eq, lmul_elem, map_one]
  · rename_i ne
    by_contra nz
    refine ne (Sol.ext fun s => ?_)
    have e := congrArg (pair h k) (one_tmul_mul_elem s)
    simp only [map_mul, pair_tmul, map_one, one_mul, mul_one] at e
    exact mul_right_cancel₀ nz e.symm

private def pix (h : F) : S ⊗[R] S →ₐ[R] K ⊗[R] S :=
  Algebra.TensorProduct.map (Sol.equivAlgHom h) (.id _ _)

private lemma partition [IsAlgClosed K] [Fintype F] (x : S) :
    (1 : K) ⊗ₜ[R] x = ∑ h : F, h x • pix h (elem R S) := by
  classical
  suffices ∀ p : K ⊗[R] S →ₐ[K] K,
      p (1 ⊗ₜ x) = p (∑ h : F, h x • pix h (elem R S)) by
    obtain ⟨_, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun K (K ⊗[R] S)
    exact e.injective (funext fun i => this ((Pi.evalAlgHom _ _ i).comp e.toAlgHom))
  intro p
  let k : F := Sol.equivAlgHom.symm <|
    (p.restrictScalars R).comp Algebra.TensorProduct.includeRight
  have a (h : F) (t) : p (pix h t) = pair h k t := by
    induction t with
    | add _ _ ih ik => simp [ih, ik]
    | tmul y z =>
      rw [pair_tmul]
      simp only [pix, Algebra.TensorProduct.map_tmul, Sol.equivAlgHom_apply, AlgHom.id_apply]
      rw [show h y ⊗ₜ[R] z = h y • ((1 : K) ⊗ₜ[R] z) by rw [
        smul_tmul', smul_eq_mul, mul_one], map_smul]
      rfl
  change k x = _
  simp [a, delta]

end

end Diag

open Diag

/-- Fiberwise evaluation of the functional as a sum. -/
lemma mirror [IsAlgClosed K] (σ : R →+* K) [Fintype (Sol σ S)]
    (f : S →ₗ[R] R) (x : S) :
    σ (f x) = ∑ h : Sol σ S, h x * h (shadow f) := by
  let := σ.toAlgebra
  have eq : σ = algebraMap R K := rfl
  let l := (AlgebraTensorModule.rid R K K).toLinearMap ∘ₗ f.baseChange K
  have apply (y z) : l (y ⊗ₜ z) = σ (f z) * y := by
    simp [l, Algebra.smul_def, eq]
  have a (h : Sol (algebraMap R K) S) (t : S ⊗[R] S) :
      l (pix h t) = h (TensorProduct.rid R S (f.lTensor S t)) := by
    induction t with
    | add _ _ ih ik => simp [ih, ik]
    | tmul y z => simp [pix, apply, Sol.map_smul, eq]
  let : Fintype (Sol (algebraMap R K) S) := ‹Fintype (Sol σ S)›
  rw [← mul_one (σ _), ← apply, partition, map_sum]
  simp only [map_smul, a]
  rfl

open Classical in
lemma mirror_complete {σ : R →+* K} {i : Type} [Fintype i]
    (b : i → S) (f : i → S →ₗ[R] R)
    (exp : ∀ s : S, ∑ j, f j s • b j = s) (h k : Sol σ S) :
    ∑ j, h (b j) * k (shadow (f j)) = if h = k then 1 else 0 := by
  let := σ.toAlgebra
  let h' : Sol (algebraMap R K) S := h
  let k' : Sol (algebraMap R K) S := k
  let l j := (TensorProduct.rid R S).toLinearMap ∘ₗ (f j).lTensor S
  have e (t) : ∑ j, h' (b j) * k' (l j t) = pair k' h' t := by
    induction t with
    | add _ _ ih ik => simp [mul_add, Finset.sum_add_distrib, ih, ik]
    | tmul x y =>
      rw [pair_tmul]
      conv => rhs; arg 2; rw [← exp y, map_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [l, Sol.map_smul, mul_comm, mul_left_comm]
  change ∑ j, h' (b j) * k' (l j (elem R S)) = if h' = k' then 1 else 0
  rw [e, delta]
  simp only [eq_comm (a := k')]

end

/-! ## Normalization -/

namespace Table

open Function
open scoped nonZeroDivisors

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]

section

variable (M : Submonoid A) [IsLocalization M R] [IsDomain A]
  [IsIntegrallyClosed A] [Algebra.Etale R S] [Module.Finite R S]

private lemma clear (nz : M ≤ A⁰) (f : S →ₗ[R] R) :
    ∃ u : Rˣ, ∀ x : S, IsIntegral A x →
      (u : R) * f x ∈ (algebraMap A R).range := by
  obtain ⟨d, hd⟩ := (IsIntegral.of_finite R (shadow f))
    |>.exists_multiple_integral_of_isLocalization M (shadow f)
  change IsIntegral A ((d : A) • shadow f) at hd
  obtain ⟨u, hu⟩ := IsLocalization.map_units R d
  refine ⟨u, fun x hx => ?_⟩
  let K := FractionRing A
  have a : ∀ d : M, IsUnit (algebraMap A K d) :=
    fun d => IsLocalization.map_units K (⟨d, nz d.2⟩ : A⁰)
  let p : R →ₐ[A] K := IsLocalization.liftAlgHom (f := Algebra.ofId A K) a
  have ip : Injective p := (IsLocalization.lift_injective_iff a).mpr fun _ _ => by
    rw [(IsLocalization.injective R nz).eq_iff, (IsFractionRing.injective A K).eq_iff]
  let L := AlgebraicClosure K
  let e := IsScalarTower.toAlgHom A K L
  let σ := (e.comp p).toRingHom
  suffices IsIntegral A (σ ((u : R) * f x)) by
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algHom_iff
      e e.injective).mp (show IsIntegral A (e (p ((u : R) * f x))) from this))
    exact ⟨b, ip ((p.commutes b).trans hb)⟩
  have : Finite (Sol σ S) := finite_sol _
  let := Fintype.ofFinite (Sol σ S)
  rw [map_mul, mirror σ f x, Finset.mul_sum]
  apply (integralClosure A L).sum_mem
  intro h _
  let g : S →ₐ[A] L :=
    { h.toRingHom with
      commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply A R S]
        exact (h.commutes _).trans ((e.comp p).commutes a) }
  rw [mul_left_comm, hu, ← h.map_smul, IsScalarTower.algebraMap_smul]
  exact (hx.map g).mul (hd.map g)

private lemma frame [IsNoetherianRing A] (nz : M ≤ A⁰) :
    ∃ (i : Type) (_ : Fintype i) (read : S →ₗ[R] (i → R)) (put : (i → R) →ₗ[R] S),
      LeftInverse put read ∧
        ∀ x : S, IsIntegral A x → ∀ j, read x j ∈ (algebraMap A R).range := by
  have := IsLocalization.isNoetherianRing M R inferInstance
  have := Module.finitePresentation_of_finite R S
  have : Module.Projective R S := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, p, s⟩ := Module.Finite.exists_fin' R S
  obtain ⟨g, h⟩ := Module.projective_lifting_property p LinearMap.id s
  choose u hu using fun j => clear M nz ((LinearMap.proj j).comp g)
  let w : S →ₗ[R] (Fin n → R) := LinearMap.pi fun j =>
    (u j).val • ((LinearMap.proj j).comp g)
  let d : (Fin n → R) →ₗ[R] (Fin n → R) :=
    LinearMap.pi fun j => (u j)⁻¹.val • (LinearMap.proj j)
  refine ⟨Fin n, inferInstance, w, p.comp d, fun x => ?_, fun x hx j => hu j x hx⟩
  have e : d (w x) = g x := funext fun j => (u j).inv_mul_cancel_left _
  rw [LinearMap.comp_apply, e]
  exact LinearMap.congr_fun h _

end

lemma powers_integral [IsNoetherianRing A]
    {C : Type} [AddCommGroup C] [Module A C] [Module.Finite A C]
    (p : C →ₗ[A] S) (x : S) (h : ∀ j : ℕ, x ^ j ∈ LinearMap.range p) :
    IsIntegral A x := by
  let N := Algebra.adjoin A ({x} : Set S)
  have le : N.toSubmodule ≤ LinearMap.range p := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro y hy
    obtain ⟨j, rfl⟩ := Submonoid.mem_closure_singleton.mp hy
    exact h j
  have : Module.Finite A N := Module.Finite.of_injective (Submodule.inclusion le)
    (Submodule.inclusion_injective _)
  exact (IsIntegral.of_finite A (⟨x, Algebra.subset_adjoin rfl⟩ : N)).map N.val

/-- Apply a ring scalar embedding to vectors. -/
def liftVec (A R i : Type) [CommRing A] [CommRing R] [Algebra A R] :
    (i → A) →ₗ[A] (i → R) :=
  LinearMap.pi fun j => (Algebra.linearMap A R).comp (LinearMap.proj j)

/-- The denominators introduced in R are coprime enough to d. -/
def Across (R : Type) [CommRing R] [Algebra A R] (d : A) : Prop :=
  ∀ j : ℕ, ∀ r : R, algebraMap A R d ^ j * r ∈ (algebraMap A R).range →
    r ∈ (algebraMap A R).range

variable (R S) in
theorem pin [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Algebra.Etale R S] [Module.Finite R S]
    (M : Submonoid A) [IsLocalization M R] (nz : M ≤ A⁰) :
    ∃ (i : Type) (_ : Fintype i) (l : (integralClosure A S) →ₗ[A] (i → A)),
      Injective l ∧ ∀ d : A, d ≠ 0 → Across R d →
        ∀ v, d • v ∈ LinearMap.range l → v ∈ LinearMap.range l := by
  have inj := IsLocalization.injective R nz
  have := IsLocalization.isDomain_of_le_nonZeroDivisors R nz
  obtain ⟨i, _, read, put, inv, clear⟩ := frame (R := R) (S := S) M nz
  let N := integralClosure A S
  let g : N →ₗ[A] (i → R) := read.restrictScalars A ∘ₗ N.toSubmodule.subtype
  let L := liftVec A R i
  have il : Injective L := inj.comp_left
  have mem (x : N) : g x ∈ LinearMap.range L := by
    choose v hv using clear x x.property
    exact ⟨v, funext hv⟩
  let l := (LinearEquiv.ofInjective L il).symm.toLinearMap ∘ₗ g.codRestrict _ mem
  have e (x : N) : L (l x) = read x :=
    LinearEquiv.ofInjective_symm_apply L (h := il) ((g.codRestrict _ mem) x)
  refine ⟨i, ‹_›, l, fun x y h => Subtype.ext (inv.injective (by rw [← e, ← e, h])), ?_⟩
  rintro d ne across v ⟨x, hx⟩
  have rx : read x = algebraMap A R d • L v := by
    rw [← e, hx, map_smul, IsScalarTower.algebraMap_smul]
  let y := put (L v)
  have dy : algebraMap A R d • y = (x : S) := by
    rw [← put.map_smul, ← rx]
    exact inv x
  have iY : IsIntegral A y := by
    apply powers_integral (put.restrictScalars A ∘ₗ L)
    intro j
    have h (i) : read (y ^ j) i ∈ (algebraMap A R).range := by
      apply across j
      rw [← smul_eq_mul, ← Pi.smul_apply, ← read.map_smul, ← smul_pow, dy]
      exact clear _ ((show IsIntegral A (x : S) from x.property).pow _) i
    choose w hw using h
    have a : L w = read (y ^ j) := funext hw
    exact ⟨w, by rw [LinearMap.comp_apply, a]; exact inv _⟩
  refine ⟨⟨y, iY⟩, il ?_⟩
  rw [e]
  exact smul_right_injective _ ((map_ne_zero_iff _ inj).mpr ne) (by
    change algebraMap A R d • read y = _
    rw [← read.map_smul, dy, rx])

open Matrix

variable (R)

lemma extend (M : Submonoid A) [IsLocalization M R] [Module.Finite R S]
    {i : Type} [Fintype i]
    (q : Matrix i i A)
    (p : (i → A) →ₗ[A] integralClosure A S)
    (r : integralClosure A S →ₗ[A] (i → A))
    (pr : ∀ x, p (r x) = x) (rp : ∀ x, r (p x) = q *ᵥ x) :
    ∃ (put : (i → R) →ₗ[R] S) (read : S →ₗ[R] (i → R)),
      (∀ x, put (read x) = x) ∧
      (∀ x, read (put x) = q.map (algebraMap A R) *ᵥ x) ∧
      (∀ y, put (liftVec A R i y) = p y) ∧
      (∀ x : integralClosure A S, read x = liftVec A R i (r x)) ∧
      ∀ x, IsIntegral A x ↔ ∀ j, read x j ∈ (algebraMap A R).range := by
  let f := (integralClosure A S).toSubmodule.subtype
  let g := liftVec A R i
  have : IsLocalizedModule M f := by
    constructor
    · intro d
      let l := (Algebra.lmul A S).comp (IsScalarTower.toAlgHom A R S)
      rw [← l.commutes]
      exact (IsLocalization.map_units R d).map _
    · intro y
      obtain ⟨d, hd⟩ := (IsIntegral.of_finite R y)
        |>.exists_multiple_integral_of_isLocalization M y
      exact ⟨(⟨_, hd⟩, d), rfl⟩
    · intro x y h
      exact ⟨1, by rw [show x = y from Subtype.ext h]⟩
  have : IsLocalizedModule M g := IsLocalizedModule.pi M (fun _ => Algebra.linearMap A R)
  let put := IsLocalizedModule.mapExtendScalars M g f R p
  let read := IsLocalizedModule.mapExtendScalars M f g R r
  have pe (y) : put (g y) = f (p y) := IsLocalizedModule.map_apply M g f p y
  have re (x) : read (f x) = g (r x) := IsLocalizedModule.map_apply M f g r x
  have h : (put.comp read).restrictScalars A = LinearMap.id := by
    apply IsLocalizedModule.linearMap_ext M f f
    refine LinearMap.ext fun x => ?_
    change put (read (f x)) = f x
    rw [re, pe, pr]
  have k : (read.comp put).restrictScalars A =
      (q.map (algebraMap A R)).mulVecLin.restrictScalars A := by
    apply IsLocalizedModule.linearMap_ext M g g
    refine LinearMap.ext fun y => ?_
    change read (put (g y)) = q.map (algebraMap A R) *ᵥ g y
    rw [pe, re, rp]
    exact funext ((algebraMap A R).map_mulVec q y)
  have e (x) : put (read x) = x := LinearMap.congr_fun h x
  refine ⟨put, read, e, LinearMap.congr_fun k, pe, re, fun x => ⟨fun hx j => ?_, fun hx => ?_⟩⟩
  · exact ⟨r ⟨x, hx⟩ j, congrFun (re ⟨x, hx⟩).symm j⟩
  · choose v hv using hx
    rw [← e x, ← show g v = read x from funext hv, pe]
    exact (p v).property

end Table

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost

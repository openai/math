module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgTangent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Actions on tuples of homogeneous equations

Two elementary operations: variable substitution, and multiplication
by a graded matrix (entries homogeneous of degree given by degree
differences). Both are well-defined linear operations on the whole
equation space `Eqns`. We keep track of tangents and the ideal under
these operations.

We also see that graded matrices over a field make a finite-dimensional
algebra and a graded matrix of nonzero determinant is invertible there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

open MvPolynomial
open scoped Matrix

/-- Map between generators of degrees i and j: polynomial of degree i-j. -/
def HMap (i j : ℕ) {σ R : Type} [CommRing R] (p : MvPolynomial σ R) : Prop :=
  p.IsHomogeneous (i-j) ∧ (i < j → p = 0)

namespace HMap

variable {i j k : ℕ} {σ R S : Type} [CommRing R] [CommRing S]
  {p q : MvPolynomial σ R}

theorem zero : HMap i j (0 : MvPolynomial σ R) :=
  ⟨isHomogeneous_zero _ _ _, fun _ => rfl⟩

theorem const (a : R) : HMap i i (C a : MvPolynomial σ R) :=
  ⟨by simpa using isHomogeneous_C (σ := σ) a, fun h => False.elim (lt_irrefl _ h)⟩

theorem add (hp : HMap i j p) (hq : HMap i j q) : HMap i j (p+q) :=
  ⟨hp.1.add hq.1, fun h => by rw [hp.2 h, hq.2 h, add_zero]⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ a ∈ s, HMap i j (f a)) :
    HMap i j (∑ a ∈ s, f a) :=
  ⟨IsHomogeneous.sum _ _ _ fun a ha => (h a ha).1,
    fun he => Finset.sum_eq_zero fun a ha => (h a ha).2 he⟩

theorem mul (hp : HMap i j p) (hq : HMap j k q) : HMap i k (p*q) := by
  by_cases e : i < j
  · rw [hp.2 e, zero_mul]; exact zero
  by_cases e' : j < k
  · rw [hq.2 e', mul_zero]; exact zero
  exact ⟨by rw [show i-k = i-j+(j-k) by omega]; exact hp.1.mul hq.1, by omega⟩

theorem mul_homog (hp : HMap i j p) (hq : q.IsHomogeneous j) : (p*q).IsHomogeneous i := by
  simpa using (hp.mul (k := 0) (q := q) ⟨by rwa [Nat.sub_zero], by omega⟩).1

theorem map (hp : HMap i j p) (a : R →+* S) : HMap i j (map a p) :=
  ⟨hp.1.map a, fun e => by rw [hp.2 e, map_zero]⟩

theorem exists_component (hq : q.IsHomogeneous j) (p : MvPolynomial σ R) (i : ℕ) :
    ∃ r, HMap i j r ∧ homogeneousComponent i (p*q) = r*q := by
  rw [← sum_homogeneousComponent p, Finset.sum_mul, map_sum]

  let hz : ∃ r, HMap i j r ∧ (0 : MvPolynomial σ R) = r*q :=
    ⟨0, zero, (zero_mul _).symm⟩
  refine Finset.sum_induction _ (fun x => ∃ r, HMap i j r ∧ x = r*q) ?_ hz ?_
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,ha.add hb,(add_mul ..).symm⟩
  · intro x _
    have hx := homogeneousComponent_isHomogeneous x p
    rw [homogeneousComponent_of_mem (hx.mul hq)]
    split
    · exact ⟨_,⟨by rwa [show i-j=x by omega], by omega⟩, rfl⟩
    · exact hz

theorem exists_scalar (hp : HMap i j p) (h : i ≤ j) :
    ∃ a, C a = p ∧ (i ≠ j → a = 0) := by
  rcases h.lt_or_eq with h|rfl
  · exact ⟨0, by rw [map_zero, hp.2 h], fun _ => rfl⟩
  · have := hp.1
    rw [Nat.sub_self] at this
    exact ⟨_, by rw [← homogeneousComponent_zero]; exact homogeneousComponent_eq_self this,
      by simp⟩

end HMap

variable {P : Format} {R S : Type} [CommRing R] [CommRing S]

theorem Eqns.exists_row (f : Eqns P R) {p : MvPolynomial P.J R} {d : ℕ}
    (hp : p.IsHomogeneous d) (h : p ∈ f.ideal) :
    ∃ a : P.I → MvPolynomial P.J R, (∀ j, HMap d (P.d j) (a j)) ∧ p = ∑ j, a j * f j := by
  obtain ⟨b,hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  choose a ha e using fun j => HMap.exists_component (f.homog j) (b j) d
  exact ⟨a,ha,by rw [← homogeneousComponent_eq_self hp, ← hb, map_sum]; simp_rw [e]⟩

theorem Eqns.exists_row_low (f : Eqns P R) {p : MvPolynomial P.J R} {d : ℕ}
    (hp : p.IsHomogeneous d) (h : p ∈ f.ideal) (hd : ∀ i, d ≤ P.d i) :
    ∃ a : P.I → R, (∀ j, d ≠ P.d j → a j = 0) ∧ p = ∑ j, a j • f j := by
  obtain ⟨b,hb,e⟩ := f.exists_row hp h
  choose a ha he using fun j => (hb j).exists_scalar (hd j)
  exact ⟨a, he, by simp_rw [smul_eq_C_mul, ha]; exact e⟩

theorem Eqns.zero_of_low (f : Eqns P R) {p : MvPolynomial P.J R} {d : ℕ}
    (hp : p.IsHomogeneous d) (h : p ∈ f.ideal) (hd : ∀ i, d < P.d i) : p = 0 := by
  obtain ⟨a,ha,e⟩ := f.exists_row_low hp h (fun i => (hd i).le)
  exact e.trans (Finset.sum_eq_zero fun i _ => by rw [ha i (hd i).ne, zero_smul])

def mixers (P : Format) (R : Type) [CommRing R] :
    Subalgebra R (Matrix P.I P.I (MvPolynomial P.J R)) where
  carrier := {A | ∀ i j, HMap (P.d i) (P.d j) (A i j)}
  add_mem' ha hb i j := (ha i j).add (hb i j)
  mul_mem' ha hb i j := HMap.sum _ _ fun k _ => (ha i k).mul (hb k j)
  algebraMap_mem' a i j := by
    rw [Matrix.algebraMap_matrix_apply]
    split
    · subst j; exact HMap.const _
    · exact HMap.zero

def mapMix (P : Format) (a : R →+* S) : mixers P R →+* mixers P S where
  toFun A := ⟨A.val.map (map a), fun i j => (A.property i j).map a⟩
  map_one' := Subtype.ext (Matrix.map_one _ (map_zero _) (map_one _))
  map_zero' := Subtype.ext (Matrix.map_zero _ (map_zero _))
  map_add' _ _ := Subtype.ext (Matrix.map_add _ (map_add _) _ _)
  map_mul' _ _ := Subtype.ext (Matrix.map_mul ..)

variable {K : Type} [Field K]

instance : Module.Finite K (mixers P K) := by
  let H (i j) := homogeneousSubmodule P.J K (P.d i - P.d j)
  let e : mixers P K →ₗ[K] (∀ i j, H i j) :=
    { toFun := fun A i j => ⟨A.val i j, (A.property i j).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have _inst (i j : P.I) : Module.Finite K (H i j) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  exact Module.Finite.of_injective e (fun _ _ h => Subtype.ext (Matrix.ext fun i j =>
    congrArg Subtype.val (congrFun (congrFun h i) j)))

theorem unit_mix {A : mixers P K} (h : A.val.det ≠ 0) : IsUnit A := by
  have hA := (Matrix.isRegular_of_isLeftRegular_det (show IsLeftRegular A.val.det from
    fun _ _ => mul_left_cancel₀ h)).left
  have inj : Function.Injective (LinearMap.mulLeft K A) :=
    fun _ _ e => Subtype.ext (hA (congrArg Subtype.val e))
  obtain ⟨B,hB⟩ := LinearMap.surjective_of_injective inj 1
  change A * B = 1 at hB
  exact ⟨⟨A,B,hB, inj (show A * (B*A) = A*1 by rw [← mul_assoc, hB, one_mul, mul_one])⟩,rfl⟩

def mix : mixers P R →ₗ[R] Eqns P R →ₗ[R] Eqns P R where
  toFun A :=
    { toFun f := ⟨A.val *ᵥ f, fun i => IsHomogeneous.sum _ _ _ fun j _ =>
        (A.property i j).mul_homog (f.homog j)⟩
      map_add' f g := Eqns.ext (congrFun (Matrix.mulVec_add A.val f g))
      map_smul' c f := Eqns.ext (congrFun (Matrix.mulVec_smul A.val c f)) }
  map_add' A B := LinearMap.ext fun f =>
    Eqns.ext (congrFun (Matrix.add_mulVec A.val B.val f))
  map_smul' c A := LinearMap.ext fun f =>
    Eqns.ext (congrFun (Matrix.smul_mulVec c A.val f))

section Mix

variable (A B : mixers P R) (f : Eqns P R)

theorem mix_apply (i) : mix A f i = ∑ j, A.val i j * f j := rfl

theorem mix_one : mix 1 f = f := Eqns.ext (congrFun (Matrix.one_mulVec f))

theorem mix_mul : mix (A * B) f = mix A (mix B f) :=
  Eqns.ext (congrFun (Matrix.mulVec_mulVec f A.val B.val).symm)

theorem cancel_mix (U : (mixers P R)ˣ) : mix U⁻¹.val (mix U.val f) = f := by
  rw [← mix_mul, Units.inv_mul, mix_one]

theorem map_mix (a : R →+* S) : (mix A f).map a = mix (mapMix P a A) (f.map a) := by
  ext i : 1
  rw [Eqns.map_apply, mix_apply, mix_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_mul _ _ _

theorem mix_ideal_le : (mix A f).ideal ≤ f.ideal :=
  Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => by
    change mix A f i ∈ f.ideal
    rw [mix_apply]
    exact Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _)))

theorem mix_ideal (h : IsUnit A) : (mix A f).ideal = f.ideal := by
  rcases h with ⟨U,rfl⟩
  apply le_antisymm (mix_ideal_le ..)
  simpa only [cancel_mix] using mix_ideal_le U⁻¹.val (mix U.val f)

theorem exists_mix (g : Eqns P R) (h : ∀ i, g i ∈ f.ideal) :
    ∃ A, mix A f = g := by
  choose a ha e using fun i => f.exists_row (g.homog i) (h i)
  exact ⟨⟨.of a,ha⟩, Eqns.ext (fun i => (e i).symm)⟩

end Mix

variable {J : Type} [Fintype J]

def vel (B : Matrix J J R) : Derivation R (MvPolynomial J R) (MvPolynomial J R) :=
  ∑ j, mulX B j • pderiv j

theorem vel_apply (B : Matrix J J R) (p) :
    vel B p = ∑ j, pderiv j p * mulX B j := by
  let e : Derivation R (MvPolynomial J R) (MvPolynomial J R) →+ _ :=
    ⟨⟨fun D => D p,rfl⟩, fun _ _ => rfl⟩
  change e (vel B) = _
  rw [vel, map_sum]
  exact Finset.sum_congr rfl fun j _ => mul_comm ..

theorem vel_X (B : Matrix J J R) (j) : vel B (X j) = mulX B j := by
  classical
  simp [vel_apply, pderiv_X, Pi.single_apply]

theorem Eqns.jacAct_vel (f : Eqns P R) (B : Matrix P.J P.J R) (i) :
    f.jacAct B i = vel B (f i) := by rw [vel_apply, jacAct_apply]

namespace Eqns

variable (f δ : Eqns P R)

def Witness (B : Matrix P.J P.J R) : Prop :=
  ∀ i, δ i - f.jacAct B i ∈ f.ideal

theorem mem_W_iff : δ ∈ f.W ↔ ∃ B, f.Witness δ B := f.mem_W

variable {f δ}

theorem Witness.mix {B} (h : f.Witness δ B) {A : mixers P R} (hA : IsUnit A) :
    (mix A f).Witness (mix A δ) B := by
  intro i
  rw [mix_ideal _ _ hA, jacAct_vel, mix_apply, mix_apply, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← sub_sub, ← mul_sub, ← jacAct_vel]
  exact f.ideal.sub_mem (f.ideal.mul_mem_left _ (h j))
    (f.ideal.mul_mem_right _ (Ideal.subset_span (Set.mem_range_self _)))

theorem mix_mem_W {A : mixers P R} (hA : IsUnit A) (h : δ ∈ f.W) :
    mix A δ ∈ (mix A f).W :=
  let ⟨B,h⟩ := (mem_W_iff ..).mp h
  (mem_W_iff ..).mpr ⟨B, h.mix hA⟩

end Eqns

def subVar (B : Matrix J J R) : MvPolynomial J R →ₐ[R] MvPolynomial J R :=
  aeval (mulX B)

section Sub

variable (A B : Matrix J J R)

@[simp] theorem subVar_X (j) : subVar A (X j) = mulX A j := aeval_X ..

@[simp] theorem subVar_C (c) : subVar A (C c) = C c := (subVar A).commutes c

theorem homog_subVar {p : MvPolynomial J R} {d} (hp : p.IsHomogeneous d) :
    (subVar A p).IsHomogeneous d := by
  simpa [subVar] using hp.aeval _ (homog_mulX A)

theorem eval_subVar (x) (p) : eval x (subVar A p) = eval (A *ᵥ x) p := by
  refine DFunLike.congr_fun (show (eval x).comp (subVar A).toRingHom = eval _ from ?_) p
  ext
  · simp
  · simp [mulX_apply]
    rfl

theorem map_subVar (a : R →+* S) (p) :
    map a (subVar A p) = subVar (A.map a) (map a p) := by
  refine DFunLike.congr_fun (show (map a).comp (subVar A).toRingHom =
    (subVar _).toRingHom.comp (map a) from ?_) p
  ext <;> simp

theorem subVar_mulX (j) : subVar B (mulX A j) = mulX (A*B) j := by
  rw [mulX_apply, map_sum]
  simp_rw [map_mul, subVar_C, subVar_X]
  change ((A.map C) *ᵥ (B.map C) *ᵥ X) j = _
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  rfl

theorem subVar_mul (p) : subVar (A*B) p = subVar B (subVar A p) := by
  refine DFunLike.congr_fun (show subVar (A*B) = (subVar B).comp (subVar A) from ?_) p
  ext
  rw [AlgHom.comp_apply, subVar_X, subVar_X, subVar_mulX]

theorem subVar_one [DecidableEq J] (p : MvPolynomial J R) : subVar 1 p = p := by
  refine DFunLike.congr_fun (show subVar 1 = AlgHom.id R (MvPolynomial J R) from ?_) p
  ext
  simp

theorem vel_mulX (j) : vel B (mulX A j) = mulX (A*B) j := by
  rw [← subVar_mulX, mulX_apply, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Derivation.leibniz, vel_X, map_mul, subVar_X, subVar_C,
      show vel B (C _) = 0 from (vel B).map_algebraMap _, smul_zero, add_zero, smul_eq_mul]

theorem vel_subVar {A B B' : Matrix J J R} (h : B*A = A*B') (p) :
    vel B' (subVar A p) = subVar A (vel B p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [subVar_C, show vel B (C c) = 0 from (vel _).map_algebraMap _, map_zero]
    exact (vel _).map_algebraMap _
  | add _ _ h k => simp [h,k]
  | mul_X p j ih =>
    simp only [map_mul, Derivation.leibniz, subVar_X, vel_mulX, vel_X,
      smul_eq_mul, map_add, subVar_mulX, ih, h]

end Sub

section Change

def changeVar (P : Format) (A : Matrix P.J P.J R) : Eqns P R →ₗ[R] Eqns P R where
  toFun f := ⟨fun i => subVar A (f i), fun i => homog_subVar A (f.homog i)⟩
  map_add' f g := Eqns.ext (fun i => map_add (subVar A) (f i) (g i))
  map_smul' c f := Eqns.ext (fun i => map_smul (subVar A) c (f i))

variable (f : Eqns P R) (A B : Matrix P.J P.J R)

theorem changeVar_apply (i) : changeVar P A f i = subVar A (f i) := rfl

theorem changeVar_one : changeVar P 1 f = f := Eqns.ext (fun i => subVar_one (f i))

theorem changeVar_mul :
    changeVar P (A*B) f = changeVar P B (changeVar P A f) :=
  Eqns.ext fun i => subVar_mul A B (f i)

theorem map_changeVar (a : R →+* S) :
    (changeVar P A f).map a = changeVar P (A.map a) (f.map a) :=
  Eqns.ext fun i => map_subVar A a (f i)

theorem sub_mem_ideal_change {p : MvPolynomial P.J R} (hp : p ∈ f.ideal) :
    subVar A p ∈ (changeVar P A f).ideal := by
  suffices f.ideal ≤ (changeVar P A f).ideal.comap (subVar A) from this hp
  exact Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i =>
    (show changeVar P A f i ∈ _ from Ideal.subset_span (Set.mem_range_self i)))

theorem jac_changeVar {A B B' : Matrix P.J P.J R} (h : B*A = A*B') :
    (changeVar P A f).jacAct B' = changeVar P A (f.jacAct B) :=
  Eqns.ext fun i => by
    rw [Eqns.jacAct_vel, changeVar_apply, changeVar_apply, Eqns.jacAct_vel, vel_subVar h]

variable (g : GL P.J R)

theorem cancel_changeVar : changeVar P g⁻¹.val (changeVar P g.val f) = f := by
  rw [← changeVar_mul, Units.mul_inv, changeVar_one]

theorem Eqns.Witness.transport {f δ : Eqns P R} {B} (h : f.Witness δ B) :
    (changeVar P g.val f).Witness (changeVar P g.val δ) (g⁻¹.val * (B * g.val)) := by
  intro i
  rw [jac_changeVar _ (show B * g.val = _ by rw [← mul_assoc g.val, Units.mul_inv, one_mul]),
    changeVar_apply, changeVar_apply, ← map_sub]
  exact sub_mem_ideal_change _ _ (h i)

theorem changeVar_mem_W {δ : Eqns P R} (h : δ ∈ f.W) :
    changeVar P g.val δ ∈ (changeVar P g.val f).W :=
  let ⟨_,h⟩ := (f.mem_W_iff δ).mp h
  (Eqns.mem_W_iff ..).mpr ⟨_,h.transport g⟩

end Change
end OAI.NumberTheory.Transcendence.MumfordTate.H.CI

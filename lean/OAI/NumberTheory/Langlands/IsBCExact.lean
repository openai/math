module

public import OAI.NumberTheory.Langlands.IsBCTensor
public import Mathlib.RingTheory.RingHom.Flat
public import OAI.NumberTheory.Langlands.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import OAI.NumberTheory.Langlands.Change

/-! # Base change: finite products, exactness, detection -/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open TensorProduct

variable {A B ι : Type} [CommRing A] [CommRing B] {σ : A →+* B}
variable {M N : ι → Type}
  [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
  [∀ i, AddCommGroup (N i)] [∀ i, Module B (N i)]

def piMapSL (f : ∀ i, M i →ₛₗ[σ] N i) : (∀ i, M i) →ₛₗ[σ] (∀ i, N i) where
  toFun x i := f i (x i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun i => (f i).map_smulₛₗ _ _

lemma IsBC.piMap [Finite ι] {f : ∀ i, M i →ₛₗ[σ] N i}
    (h : ∀ i, IsBC (f i)) : IsBC (piMapSL f) := by
  let := σ.toAlgebra
  classical
  cases nonempty_fintype ι
  let E := piRight A B B M ≪≫ₗ
    .piCongrRight (fun i => IsBC.fromTensor (R := A) (S := B) (h i))
  refine (congrArg IsBC ?_).mp ((IsBC.equiv E).comp (isBC_extendSL A B _))
  refine LinearMap.ext fun m => ?_
  change E (1 ⊗ₜ m) = _
  unfold E
  rw [LinearEquiv.trans_apply]
  rw [piRight_apply, piRightHom_tmul]
  funext i
  simpa only [one_smul] using! IsBC.fromTensor_tmul (R := A) (S := B) (h i) 1 (m i)

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.IsBC

open Function TensorProduct

variable {A B : Type} [CommRing A] [CommRing B]
variable {L : Type} [AddCommGroup L] [Module A L]
variable {M : Type} [AddCommGroup M] [Module A M]
variable {N : Type} [AddCommGroup N] [Module A N]
variable {L' : Type} [AddCommGroup L'] [Module B L']
variable {M' : Type} [AddCommGroup M'] [Module B M']
variable {N' : Type} [AddCommGroup N'] [Module B N']
variable {f : L →ₗ[A] M} {g : M →ₗ[A] N}
variable {f' : L' →ₗ[B] M'} {g' : M' →ₗ[B] N'}

lemma fromTensor_natural [Algebra A B] {u : L →ₛₗ[algebraMap A B] L'}
    {v : M →ₛₗ[algebraMap A B] M'} (hu : IsBC u) (hv : IsBC v)
    (p : ∀ x, v (f x) = f' (u x)) (t : B ⊗[A] L) :
    hv.fromTensor (f.lTensor B t) = f' (hu.fromTensor t) := by
  induction t with
  | tmul => simp [p]
  | add _ _ h h' => simp [h, h']

variable {σ : A →+* B} {u : L →ₛₗ[σ] L'} {v : M →ₛₗ[σ] M'} {w : N →ₛₗ[σ] N'}

lemma injective_of_flat (hu : IsBC u) (hv : IsBC v) (p : ∀ x, v (f x) = f' (u x))
    (flat : σ.Flat) (inj : Injective f) : Injective f' := by
  obtain ⟨alg, rfl⟩ : ∃ _ : Algebra A B, algebraMap A B = σ := ⟨σ.toAlgebra, rfl⟩
  have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp flat
  intro x y h
  obtain ⟨x, rfl⟩ := hu.fromTensor.surjective x
  obtain ⟨y, rfl⟩ := hu.fromTensor.surjective y
  rw [← hu.fromTensor_natural hv p, ← hu.fromTensor_natural hv p] at h
  exact congrArg _ (Module.Flat.lTensor_preserves_injective_linearMap _ inj
    (hv.fromTensor.injective h))

lemma preserves_exact (hu : IsBC u) (hv : IsBC v) (hw : IsBC w)
    (p : ∀ x, v (f x) = f' (u x)) (q : ∀ y, w (g y) = g' (v y))
    (ex : Exact f g) (h : σ.Flat ∨ Surjective g) :
    Exact f' g' := by
  obtain ⟨alg, rfl⟩ : ∃ _ : Algebra A B, algebraMap A B = σ := ⟨σ.toAlgebra, rfl⟩
  rw [RingHom.flat_algebraMap_iff] at h
  have tex : Exact (f.lTensor B) (g.lTensor B) := h.elim
    (fun (h : Module.Flat A B) => Module.Flat.lTensor_exact B ex)
    (lTensor_exact B ex)
  intro y
  obtain ⟨y, rfl⟩ := hv.fromTensor.surjective y
  rw [← hv.fromTensor_natural hw q, map_eq_zero_iff _ hw.fromTensor.injective, tex y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (hu.fromTensor_natural hv p x).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := hu.fromTensor.surjective x
    exact ⟨x, hv.fromTensor.injective ((hu.fromTensor_natural hv p x).trans hx)⟩

lemma of_right_exact (hu : IsBC u) (hv : IsBC v)
    (ex : Exact f g) (h : Surjective g) (ex' : Exact f' g') (h' : Surjective g')
    (p : ∀ x, v (f x) = f' (u x)) (q : ∀ y, w (g y) = g' (v y)) :
    IsBC w := by
  obtain ⟨alg, rfl⟩ : ∃ _ : Algebra A B, algebraMap A B = σ := ⟨σ.toAlgebra, rfl⟩
  let := Module.compHom L' (algebraMap A B)
  have : IsScalarTower A B L' := .of_algebraMap_smul fun _ _ => rfl
  let := Module.compHom M' (algebraMap A B)
  have : IsScalarTower A B M' := .of_algebraMap_smul fun _ _ => rfl
  let := Module.compHom N' (algebraMap A B)
  have : IsScalarTower A B N' := .of_algebraMap_smul fun _ _ => rfl
  exact isBC_iff.mpr (IsBaseChange.of_right_exact B (ofSL u) (ofSL v) (ofSL w)
    (LinearMap.ext p) (LinearMap.ext q)
    (isBC_iff.mp hu) (isBC_iff.mp hv) ex h ex' h')

lemma of_left_exact (hv : IsBC v) (hw : IsBC w) (flat : σ.Flat)
    (ex : Exact f g) (h : Injective f) (ex' : Exact f' g') (h' : Injective f')
    (p : ∀ x, v (f x) = f' (u x)) (q : ∀ y, w (g y) = g' (v y)) :
    IsBC u := by
  obtain ⟨alg, rfl⟩ : ∃ _ : Algebra A B, algebraMap A B = σ := ⟨σ.toAlgebra, rfl⟩
  have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp flat
  let := Module.compHom L' (algebraMap A B)
  have : IsScalarTower A B L' := .of_algebraMap_smul fun _ _ => rfl
  let := Module.compHom M' (algebraMap A B)
  have : IsScalarTower A B M' := .of_algebraMap_smul fun _ _ => rfl
  let := Module.compHom N' (algebraMap A B)
  have : IsScalarTower A B N' := .of_algebraMap_smul fun _ _ => rfl
  exact isBC_iff.mpr (IsBaseChange.of_left_exact B (ofSL u) (ofSL v) (ofSL w)
    (LinearMap.ext p) (LinearMap.ext q)
    (isBC_iff.mp hv) (isBC_iff.mp hw) ex h ex' h')

end OAI.NumberTheory.Langlands.IsBC

namespace OAI.NumberTheory.Langlands

variable {A B M N : Type} [CommRing A] [CommRing B]
variable [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
variable {σ : A →+* B} {f : M →ₛₗ[σ] N}

/-- A module element vanishes in some neighborhood of a prime. -/
def NearZero (p : PrimeSpectrum A) (m : M) : Prop :=
  ∃ s ∉ p.asIdeal, s • m = 0

lemma eq_zero_of_near {m : M} (h : ∀ p : PrimeSpectrum A, NearZero p m) : m = 0 := by
  let I : Ideal A := (LinearMap.toSpanSingleton A M m).ker
  by_cases hI : I = ⊤
  · have : (1 : A) ∈ I := by simp [hI]
    simpa using show (1 : A) • m = 0 from this
  obtain ⟨p, hp, le⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨s, hs, hs'⟩ := h ⟨p, hp.isPrime⟩
  exact (hs (le hs')).elim

lemma NearZero.of_eq_zero {m : M} (p : PrimeSpectrum A) (h : m = 0) : NearZero p m :=
  ⟨1, p.isPrime.one_notMem, by simp [h]⟩

lemma IsBC.nearZero (hf : IsBC f) (flat : σ.Flat)
    {m : M} {q : PrimeSpectrum B} (h : NearZero q (f m)) :
    NearZero (q.comap σ) m := by
  let g := LinearMap.toSpanSingleton A M m
  let g' := LinearMap.toSpanSingleton B N (f m)
  have nat (x) : f (g x) = g' (σ x) := f.map_smulₛₗ _ _
  let u : g.ker →ₛₗ[σ] g'.ker := σ.toSemilinearMap.restrict fun x (hx : g x = 0) =>
    show g' (σ x) = 0 by rw [← nat, hx, map_zero]
  have hu : IsBC u := (IsBC.ringHom σ).of_left_exact hf flat
    g.exact_subtype_ker_map g.ker.subtype_injective
    g'.exact_subtype_ker_map g'.ker.subtype_injective
    (fun _ => rfl) nat
  obtain ⟨s, hs, hs'⟩ := h
  by_contra bad
  have all (y : g'.ker) : y.val ∈ q.asIdeal := by
    induction y using hu.inductionOn with
    | mem x => exact by_contra fun hx => bad ⟨x.val, hx, x.property⟩
    | add _ _ a b => exact q.asIdeal.add_mem a b
    | smul _ _ a => exact q.asIdeal.smul_mem _ a
  exact hs (all ⟨s, hs'⟩)

/-- Membership locally. -/
def NearMem (p : PrimeSpectrum A) (m : M) (P : Submodule A M) : Prop :=
  NearZero p (P.mkQ m)

lemma mem_of_near {m : M} {P : Submodule A M} (h : ∀ p, NearMem p m P) :
    m ∈ P :=
  (Submodule.Quotient.mk_eq_zero P).mp (eq_zero_of_near h)

lemma IsBC.nearMem (hf : IsBC f) (flat : σ.Flat)
    (q : PrimeSpectrum B) {m : M} {P : Submodule A M}
    (h : f m ∈ spanMap f P) :
    NearMem (q.comap σ) m P :=
  (hf.mapQ P).nearZero flat (.of_eq_zero q ((Submodule.Quotient.mk_eq_zero _).mpr h))


lemma IsBC.range_le_spanMap {M' N' : Type} [AddCommGroup M'] [Module A M']
    [AddCommGroup N'] [Module B N'] {g : M' →ₛₗ[σ] N'}
    {i : M →ₗ[A] M'} {j : N →ₗ[B] N'} (hf : IsBC f)
    (h : ∀ x, j (f x) = g (i x)) : j.range ≤ spanMap g i.range := by
  rintro _ ⟨x, rfl⟩
  induction x using hf.inductionOn with
  | mem x => exact h x ▸ mem_spanMap ⟨_, rfl⟩
  | add _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands

variable {A B M N : Type} [CommRing A] [CommRing B]
variable [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
variable {σ : A →+* B} {f : M →ₛₗ[σ] N}

/-- A test at the prime `p` for whether `f` exhibits base change. -/
def TestsBC (f : M →ₛₗ[σ] N) (p : PrimeSpectrum B) : Prop :=
  ∃ (C : Type) (_ : CommRing C) (τ : B →+* C), τ.Flat ∧
    (∃ q : PrimeSpectrum C, q.comap τ = p) ∧
    ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module C Z) (h : N →ₛₗ[τ] Z),
      IsBC h ∧ (
        letI : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
        IsBC (h.comp f : M →ₛₗ[τ.comp σ] Z))

lemma IsBC.descend (test : ∀ p, TestsBC f p) : IsBC f := by
  have H := isBC_toChange σ M
  rw [H.iff_bijective_lift]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    refine eq_zero_of_near (fun (p : PrimeSpectrum B) => ?_)
    obtain ⟨C, _, τ, flat, ⟨q, rfl⟩, Z, _, _, h, _, hh⟩ := test p
    have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
    have K : IsBC (h.comp (H.lift f)) := by
      rw [← H.comp_iff (ρ := τ.comp σ)]
      convert hh using 1
      ext; simp
    exact K.nearZero flat (.of_eq_zero _ (by simp [hx]))
  · intro y
    change y ∈ (H.lift f).range
    refine mem_of_near (fun (p : PrimeSpectrum B) => ?_)
    obtain ⟨C, _, τ, flat, ⟨q, rfl⟩, Z, _, _, h, bc, hh⟩ := test p
    apply bc.nearMem flat q
    induction h y using hh.inductionOn with
    | mem x => exact mem_spanMap ⟨_, H.lift_apply f x⟩
    | add _ _ a b => exact Submodule.add_mem _ a b
    | smul _ _ a => exact Submodule.smul_mem _ _ a

end OAI.NumberTheory.Langlands

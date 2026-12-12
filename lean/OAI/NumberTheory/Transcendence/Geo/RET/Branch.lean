module

import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Scheme.Radicial
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangentDefs
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import OAI.NumberTheory.Transcendence.Deep.Jet.Normal
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Support

/-!
# Normal branch argument: commutative algebra

In a flat extension B of a Noetherian normal domain A, with B local,
let J be a finitely generated ideal dominating the base (cutting out
a closed subscheme which meets the generic fiber). If it cuts out a
clopen subscheme over points of codimension ≤ 1 (pull back to the
local ring on the base), then J=0. We will apply this to analytic
branches that are immersive.
-/

public section

open Function

namespace OAI.NumberTheory.Transcendence.BranchAlg

variable {A : Type*} [CommRing A]
  [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]

section Hartogs

variable (I : Ideal A)

omit [IsNoetherianRing A] [IsIntegrallyClosed A] in
private lemma nz
    (h : ∀ p : Ideal A, p.IsPrime → p.height ≤ 1 → ¬ I ≤ p) :
    ∃ a : I, (a:A) ≠ 0 := by
  have := h ⊥ (by infer_instance) (by simp)
  by_contra! he
  exact this (fun x hx => he ⟨x, hx⟩)

private lemma dual
    (h : ∀ p : Ideal A, p.IsPrime → p.height ≤ 1 → ¬ I ≤ p)
    (f : I →ₗ[A] A) : ∃ c, ∀ a : I, f a = (a:A) * c := by
  obtain ⟨b, hb⟩ := nz I h
  let g := algebraMap A (FractionRing A)
  have gi : Injective g := IsFractionRing.injective _ _
  let c := g (f b) / g b
  have hc (a : I) : g (f a) = c * g a := by
    unfold c
    have comm : (a:A) • b = (b:A) • a := Subtype.ext (mul_comm _ _)
    apply_fun f at comm
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at comm
    rw [div_mul_eq_mul_div, eq_div_iff ((map_ne_zero_iff g gi).mpr hb), ← map_mul, ← map_mul,
      mul_comm (f a), ← comm, mul_comm (f b)]
  obtain ⟨d, hd⟩ := Deep.Jet.hartogs (B := A) c (fun p hp ht => by
    obtain ⟨a, ha, hp⟩ := Set.not_subset.mp (show ¬ (I : Set A) ⊆ p from h p hp ht)
    exact ⟨a, hp, f ⟨a, ha⟩, hc ⟨a, ha⟩⟩)
  change g d = c at hd
  exact ⟨d, fun a => gi (by rw [map_mul, hc, hd, mul_comm])⟩

/-- Hartogs for flat targets. A hom on an ideal avoiding codimension one
extends to the whole ring. -/
lemma extends_flat
    (h : ∀ p : Ideal A, p.IsPrime → p.height ≤ 1 → ¬ I ≤ p)
    {M : Type*} [AddCommGroup M] [Module A M] [Module.Flat A M]
    (f : I →ₗ[A] M) : ∃ c, ∀ a : I, f a = (a:A) • c := by
  have : Module.FinitePresentation A I := by apply Module.finitePresentation_of_finite
  obtain ⟨n, f, g, rfl⟩ := Module.Flat.exists_factorization_of_finitePresentation f
  choose c hc using fun i => dual I h ((Finsupp.lapply i) ∘ₗ f)
  let d := Finsupp.equivFunOnFinite.symm c
  refine ⟨g d, fun a => ?_⟩
  rw [← map_smul, LinearMap.comp_apply]
  congr 1
  ext i
  exact hc i a

end Hartogs

universe u
variable {B : Type u} [CommRing B]

section

open Module

private theorem clopen_aux
    [IsLocalRing B] [Algebra A B] [Flat A B] (J : Ideal B)
    (hd : J.comap (algebraMap A B) = ⊥)
    (I : Ideal A) (hi : ∀ a ∈ I, algebraMap A B a ∈ J ⊔ annihilator B J)
    (hc : ∀ p : Ideal A, p.IsPrime → p.height ≤ 1 → ¬ I ≤ p) :
    J = ⊥ := by
  obtain ⟨a, ha⟩ := nz I hc
  choose f hf hh using fun b : I =>
    (show ∃ x ∈ J, ∀ y ∈ J, x*y = (b:A) • y from by
      obtain ⟨x, hx, z, hz, sum⟩ := Submodule.mem_sup.mp (hi b b.2)
      refine ⟨x, hx, fun y hy => ?_⟩
      have hz' : z*y = 0 := congrArg Subtype.val (mem_annihilator.mp hz ⟨y, hy⟩)
      rw [Algebra.smul_def, ← sum, add_mul, hz', add_zero])
  have hcross (b : I) : (a:A) • f b = (b:A) • f a := by
    rw [← hh a _ (hf b), ← hh b _ (hf a), mul_comm]
  let g : I →ₗ[A] B := {
    toFun := f
    map_add' := fun x y => by
      rw [← smul_right_inj ha, hcross, smul_add, hcross, hcross, ← add_smul]; rfl
    map_smul' := fun c x => by
      rw [← smul_right_inj ha, hcross, smul_comm (a:A), hcross, RingHom.id_apply, ← mul_smul]; rfl }
  obtain ⟨e, he⟩ := extends_flat I hc g
  have hea : f a = (a:A) • e := he a
  have hnu : ¬ IsUnit e := by
    rintro ⟨u, rfl⟩
    apply ha
    change (a:A) ∈ (⊥ : Ideal A)
    rw [← hd]
    rw [Ideal.mem_comap, ← Units.mul_inv_cancel_right (algebraMap A B a) u,
      ← Algebra.smul_def, ← hea]
    exact J.mul_mem_right _ (hf a)
  have hu : IsUnit (1-e) := (IsLocalRing.isUnit_or_isUnit_one_sub_self e).resolve_left hnu
  refine bot_unique (fun y hy => hu.mul_right_eq_zero.mp ?_)
  rw [← smul_right_inj ha, smul_zero, sub_mul, one_mul, smul_sub, ← smul_mul_assoc,
    ← hea, hh _ _ hy, sub_self]

private theorem no_dual
    {M : Type*} [AddCommGroup M] [Module B M]
    (K : Type*) [Field K] [Algebra B K]
    (hnt : Nontrivial (TensorProduct B K M))
    (h : ∀ l : M →ₗ[B] K, l = 0) : False := by
  obtain ⟨l, hl⟩ := exists_ne
    (0 : TensorProduct B K M →ₗ[K] K)
  obtain ⟨l, rfl⟩ := (LinearMap.liftBaseChangeEquiv K).surjective l
  exact hl (by rw [h l, map_zero])

private theorem not_support_dual
    {M : Type*} [AddCommGroup M] [Module B M] [Module.Finite B M]
    (p : PrimeSpectrum B)
    (h : ∀ (K : Type u) [Field K] [Algebra B K], RingHom.ker (algebraMap B K) = p.asIdeal →
      ∀ l : M →ₗ[B] K, l = 0) :
    p ∉ Module.support B M := by
  intro hm
  exact no_dual p.asIdeal.ResidueField
    ((mem_support_iff_nontrivial_residueField_tensorProduct _).mp hm)
    (h _ (Ideal.ker_algebraMap_residueField _))
/-- A dominating ideal clopen over codimension ≤ 1 vanishes.

Here `hc` expresses that J is trivial locally at every prime containing
J and lying over a point in codimension ≤ 1. We state the condition in
dual form for use with tangent spaces. -/
theorem clopen
    [IsLocalRing B] (f : A →+* B) (hf : f.Flat)
    (J : Ideal B) [Module.Finite B J]
    (hd : J.comap f = ⊥)
    (hc : ∀ (K : Type u) [Field K] [Algebra B K],
      J ≤ RingHom.ker (algebraMap B K) →
      ((RingHom.ker (algebraMap B K)).comap f).height ≤ 1 →
      ∀ l : J →ₗ[B] K, l = 0) :
    J = ⊥ := by
  let := f.toAlgebra
  have : Flat A B := hf
  let K := J ⊔ annihilator B J
  apply clopen_aux J hd (K.comap f) (fun _ h => h)
  intro p hp ht hle
  obtain ⟨P, hP, hKP, hdis⟩ := K.exists_le_prime_disjoint (p.primeCompl.map f)
    (Set.disjoint_left.mpr (by rintro _ hx ⟨a, ha, rfl⟩; exact ha (hle hx)))
  have hsmall : (P.comap f).height ≤ 1 := by
    refine le_trans (Ideal.height_mono (J := p) (fun a ha => ?_)) ht
    by_contra h
    exact Set.disjoint_left.mp hdis ha ⟨a, h, rfl⟩
  have hm : (⟨P, hP⟩ : PrimeSpectrum B) ∈ Module.support B J :=
    mem_support_iff_of_finite.mpr (sup_le_iff.mp hKP).2
  refine not_support_dual _ (fun K _ _ e => hc K (e.symm ▸ ?_) (e.symm ▸ hsmall)) hm
  exact (sup_le_iff.mp hKP).1

end

open RingHom

variable {R C : Type*} [CommRing R] [CommRing C]
  {d : ℕ}

/-- Retraction criterion.

A normal Noetherian domain A, with a d-tuple t. For field points in
codimension ≤ 1, suppose t is tangent-injective if tangent-surjective
(e.g., tangent dimension ≤ d).

A flat local algebra B over A with retract C, fixing t and scalars.
Require the kernel to be generated by retraction differences from elements
of A. If C still contains a copy of A, and the t-coordinates on C admit
partial derivatives, the retraction is trivial.
-/
theorem retract
    (r : R →+* A) (t : Fin d → A)
    (hd : ∀ (K : Type u) [Field K] (x : A →+* K), (ker x).height ≤ 1 →
      Surjective (Tangent.evalPi r x t) → Injective (Tangent.evalPi r x t))
    [IsLocalRing B] [IsNoetherianRing B]
    (f : A →+* B) (hf : f.Flat)
    (p : B →+* C) (s : C →+* B) (hps : ∀ c, p (s c) = c)
    (ht : ∀ i, s (p (f (t i))) = f (t i))
    (hr : ∀ a, s (p (f (r a))) = f (r a))
    (hg : ∀ I : Ideal B, (∀ a, f a - s (p (f a)) ∈ I) → ker p ≤ I)
    (hdense : Injective (p.comp f))
    (hder : ∀ i : Fin d, ∃ v : (p.comp (f.comp r)).Tangent (RingHom.id C),
      ∀ j, v (p (f (t j))) = if i = j then 1 else 0) :
    Injective p := by
  apply (injective_iff_ker_eq_bot p).mpr
  apply clopen f hf
  · exact (injective_iff_ker_eq_bot _).mp hdense
  intro K _ _ hle hcod l
  let g := algebraMap B K
  let x := g.comp f
  let δ : A → ker p := fun a => ⟨f a - s (p (f a)), by rw [mem_ker, map_sub, hps, sub_self]⟩
  have gx (a : A) : g (s (p (f a))) = g (f a) := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub]
    exact hle (δ a).2

  -- Tangent-injectivity at this point
  have inj : Injective (Tangent.evalPi r x t) := by
    refine hd K x hcod (fun y => ?_)
    have lift (i : Fin d) : ∃ v : r.Tangent x, ∀ j, v (t j) = if i = j then 1 else 0 := by
      obtain ⟨v, hv⟩ := hder i
      let w := Tangent.map (g.comp s) v
      refine ⟨Tangent.push (.id R) (p.comp f) rfl (RingHom.ext gx) w, fun j => ?_⟩
      change (g.comp s) (v (p (f (t j)))) = _
      rw [hv]
      split
      · rw [map_one]
      · rw [map_zero]
    choose v hv using lift
    refine ⟨∑ i, y i • v i, funext fun i => ?_⟩
    simp [Tangent.evalPi_apply, Tangent.sum_apply, hv]

  -- The difference between A and its retraction gives a tangent vector
  have add (a b : A) : δ (a+b) = δ a + δ b := by
    apply Subtype.ext
    simp [δ, add_sub_add_comm]
  have mul (a b : A) : δ (a*b) = f a • δ b + s (p (f b)) • δ a := by
    apply Subtype.ext
    simp [δ, mul_sub]
    rw [mul_comm (s _) (f a), mul_comm (s (p (f b))) (s _)]
    abel
  let v : r.Tangent x := Tangent.mk (fun a => l (δ a))
    (fun a b => by rw [add, map_add])
    (fun a b => by
      rw [mul, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def,
        show algebraMap B K = g from rfl, gx]; rfl)
    (fun c => by
      have : δ (r c) = 0 := Subtype.ext (sub_eq_zero.mpr (hr c).symm)
      rw [this, map_zero])
  have hv : v = 0 := by
    apply inj
    funext i
    have : δ (t i) = 0 := Subtype.ext (sub_eq_zero.mpr (ht i).symm)
    change l (δ (t i)) = 0
    rw [this, map_zero]

  -- Thus l vanishes on generators
  have kle := hg ((LinearMap.ker l).map (ker p).subtype)
    (fun a => ⟨δ a, show v a = 0 by rw [hv]; rfl, rfl⟩)
  refine LinearMap.ext fun b => ?_
  obtain ⟨c, hc, he⟩ := kle b.2
  obtain rfl : c = b := Subtype.ext he
  exact hc

end OAI.NumberTheory.Transcendence.BranchAlg

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Scheme.pt

universe w
variable {X S : Scheme.{w}} {K : Type w}

-- Generalizing smooth_of_dim_le_one
lemma smoothAt_codimOne {k : Type w} [Field k] [PerfectField k]
    (π : X ⟶ Sp k) [LocallyOfFiniteType π] (x : X)
    [IsDomain (X.Os x)] [IsIntegrallyClosed (X.Os x)]
    (hx : Order.coheight x ≤ 1) : π.SmoothAt x := by
  refine smoothAt_iff_regular.mpr ?_
  have : Ring.KrullDimLE 1 (X.Os x) := krullDimLE_of_coheight_le (by simpa using hx)
  have : Ring.DimensionLEOne (X.Os x) :=
    ⟨fun {p} => (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹_›) p⟩
  let e := (π.pt (X.ptOs x)).toRingHom
  let := e.toAlgebra
  have : Algebra.EssFiniteType k (X.Os x) := (π.fpAt x).essFiniteType_affine
  have := Algebra.EssFiniteType.isNoetherianRing k (X.Os x)
  have : IsDedekindRing (X.Os x) := ⟨⟩
  have : IsDedekindDomain (X.Os x) := ⟨⟩
  have := IsDedekindDomain.isPrincipalIdealRing (X.Os x)
  infer_instance

lemma coheight_ptOs_map [Field K] (x : X) (a : X.Os x →+* K) :
    Order.coheight ((X.ptOs x).map a).support = (RingHom.ker a).height := by
  have : IsPreimmersion (X.ptOs x).hom := inferInstanceAs (IsPreimmersion (X.fromSpecStalk x))
  rw [← pt_hom, support_pt, coheight_of_flat_locallyQuasiFinite,
    ← idealHeight_eq_coheight, Sp.support_asIdeal_field, Sp.toRingHom_pt]

lemma tangent_ptOs_map [CommRing K] [IsLocalRing K]
    (π : X ⟶ S) (x : X) (a : X.Os x →+* K) (v : (π.mapOs x).Tangent a) :
    ∃ w : π.Tangent ((X.ptOs x).map a), ∀ t : X.Raw, X.RegAt x t →
      w.raw t = v (t x) := by
  obtain ⟨w, hw⟩ := Tangent.exists_dualPt (f := π) ((X.ptOs x).map v.dualHom)
    (by rw [map_map, v.red_comp_dualHom])
    (by rw [pt_map, pt_map, pt_ptOs, map_map, map_map, map_map, v.dualHom_comp]; rfl)
  refine ⟨w, fun t ht => ?_⟩
  have := w.eval_dualPt t
  rw [hw, eval_map_of_reg _ _ _ (by rwa [support_ptOs]), eval_ptOs] at this
  exact (congrArg TrivSqZeroExt.snd this).symm

lemma tangent_codimOne
    {k : Type w} [Field k] [PerfectField k]
    (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    (hn : ∀ x, IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x))
    {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    (x : X) (t : Fin d → X.Os x)
    [Field K] (a : X.Os x →+* K) (ha : (RingHom.ker a).height ≤ 1)
    (hs : Function.Surjective (RingHom.Tangent.evalPi (π.mapOs x) a t)) :
    Function.Injective (RingHom.Tangent.evalPi (π.mapOs x) a t) := by
  let y := (X.ptOs x).map a
  have hy : π.SmoothAt y.support := by
    obtain ⟨_, _⟩ := hn y.support
    exact π.smoothAt_codimOne y.support ((coheight_ptOs_map x a).trans_le ha)
  choose z hz e using fun i => X.exists_regAt (t i)
  let E := π.tangentEval y (fun i => z i y.support)
  have hE : Function.Surjective E := by
    intro b
    obtain ⟨v, rfl⟩ := hs b
    obtain ⟨w, hw⟩ := π.tangent_ptOs_map x a v
    exact ⟨w, funext fun i => (hw _ (hz i)).trans (congrArg v (e i))⟩
  have hEi : Function.Injective E := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hE
    refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_surjective hE)
    rw [hy.finrank_tangent, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact_mod_cast hy.rdim_le.trans hd
  refine (injective_iff_map_eq_zero _).mpr (fun v hv => ?_)
  obtain ⟨w, hw⟩ := π.tangent_ptOs_map x a v
  have : w = 0 := by
    apply hEi
    rw [map_zero, ← hv]
    exact funext fun i => (hw _ (hz i)).trans (congrArg v (e i))
  refine RingHom.Tangent.ext fun a => ?_
  obtain ⟨b, hb, rfl⟩ := X.exists_regAt a
  rw [← hw b hb, this]
  rfl

end AlgebraicGeometry.Scheme.Hom

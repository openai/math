module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual
public import OAI.NumberTheory.Transcendence.Geo.Point.Ev
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The invariant differential associated to a linear form on Lie

We construct the differential via its pullback to an arbitrary affine scheme
(`invariant`). Its characterization is that evaluation on a tangent vector
is application of the linear form (extended to the same coefficients) to the
vector translated to zero.

The construction: lift the linear form as d f(0) with f regular at zero.
Apply f at x₁ − x₀, where x₁ is the universal first-order increment of x,
x₀ the constant increment. Its linear part gives the Kähler differential.

Later we use this also to produce ordinary globally regular forms via the
sheaf complexes, and prove the comparison with integration. The present file
is purely algebraic and also applies in finite characteristic.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open DualNumber Module
open scoped DualNumber

variable {k : Type} [Field k] {G H : AGp (Sp k)}

lemma exists_coord (ℓ : Dual k G.ratLie) :
    ∃ f : G.alg.X.Raw, G.alg.X.RegAt (0 : G.ratPt).val.support f ∧
      ∀ v : G.ratLie, v.tan.raw f = ℓ v := by
  let W : Submodule k (Dual k G.ratLie) :=
    { carrier := {ℓ | ∃ f : G.alg.X.Raw, G.alg.X.RegAt (0 : G.ratPt).val.support f ∧
          ∀ v : G.ratLie, v.tan.raw f = ℓ v}
      add_mem' := by
        rintro _ _ ⟨f,hf,h⟩ ⟨g,hg,h'⟩
        exact ⟨_, hf.add hg, fun _ => by simp [h,h']⟩
      zero_mem' := by
        refine ⟨G.alg.π.spCoord 0, G.alg.π.regAt_spCoord .., ?_⟩
        simp
      smul_mem' := by
        rintro a _ ⟨f,hf,h⟩
        refine ⟨_, (G.alg.π.regAt_spCoord a _).mul hf, fun _ => ?_⟩
        rw [Scheme.Hom.Tangent.raw_mul, Scheme.Hom.eval_spCoord, pt.property, h,
          Scheme.Hom.spCoord_def, Scheme.Hom.Tangent.raw_base]
        simp }
  have h : W.dualCoannihilator = ⊥ := by
    apply bot_unique
    intro v hv
    refine Lie.ext_regAt fun f hf => ?_
    rw [Submodule.mem_dualCoannihilator] at hv
    exact hv (Lie.eval G _ f) ⟨_, hf, fun _ => rfl⟩
  change ℓ ∈ W
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), h, Submodule.dualAnnihilator_bot]
  exact Submodule.mem_top

variable {A B : Type} [CommRing A] [CommRing B]

lemma support_zero_pt [IsLocalRing A] (s : (Sp k).pt A) :
    (0 : G.pt s).val.support = (0 : G.ratPt).val.support := by
  rw [← G.map_zero_val (s := Sp.pt (.id k)) s.toRingHom (by simp), Scheme.pt.support_map]

/-- Extend a linear form on Lie. -/
def extendDual [IsLocalRing A] (s : (Sp k).pt A) :
    Dual k G.ratLie →ₛₗ[s.toRingHom] Dual A (G.Lie s) :=
  let e (ℓ : Dual k G.ratLie) : Dual A (G.Lie s) := Lie.eval G s (exists_coord ℓ).choose
  have h (ℓ : Dual k G.ratLie) (v) : e ℓ (G.extend s v) = s.toRingHom (ℓ v) := by
    rw [show e ℓ = Lie.eval G s _ from rfl, Lie.eval_apply, extend_raw, (exists_coord ℓ).choose_spec.2]
  { toFun := e
    map_add' := fun ℓ ℓ' => LinearMap.ext_on_range (G.span_extend s) (fun v => by simp [h])
    map_smul' := fun a ℓ => LinearMap.ext_on_range (G.span_extend s) (fun v => by simp [h]) }

@[simp] lemma extendDual_extend [IsLocalRing A] (s : (Sp k).pt A)
    (ℓ : Dual k G.ratLie) (v : G.ratLie) :
    extendDual s ℓ (G.extend s v) = s.toRingHom (ℓ v) := by
  change (G.extend s v).tan.raw _ = _
  rw [extend_raw, (exists_coord ℓ).choose_spec.2]

@[simp] lemma extendDual_id (ℓ : Dual k G.ratLie) : extendDual (Sp.pt (.id k)) ℓ = ℓ :=
  LinearMap.ext_on_range (G.span_extend _) fun v => by rw [extendDual_extend, extend_id]; simp

@[simp] lemma extendDual_eval [IsLocalRing A] (s : (Sp k).pt A) (f : G.alg.X.Raw) :
    extendDual s (Lie.eval G _ f) = Lie.eval G s f :=
  LinearMap.ext_on_range (G.span_extend _) fun v => by simp [extend_raw]

@[simp] lemma extendDual_lieMap [IsLocalRing A] [IsLocalRing B] {s : (Sp k).pt A} {t : (Sp k).pt B}
    (φ : A →+* B) (h : s.map φ = t) (ℓ : Dual k G.ratLie) (v : G.Lie s) :
    extendDual t ℓ (G.lieMap φ h v) = φ (extendDual s ℓ v) :=
  lieMap_raw_of_reg φ h v (exists_coord ℓ).choose
    (by rw [support_zero_pt]; exact (exists_coord ℓ).choose_spec.1)

@[simp] lemma extendDual_d [IsLocalRing A] (s : (Sp k).pt A) (f : G ⟶ H)
    (ℓ : Dual k H.ratLie) :
    extendDual s (ℓ.comp (f.d _)) = (extendDual s ℓ).comp (f.d s) :=
  LinearMap.ext_on_range (G.span_extend _) (by simp)

namespace Invariant

open TrivSqZeroExt

variable [Algebra k A]

local instance opModule : Module Aᵐᵒᵖ Ω[A⁄k] :=
  Module.compHom _ (RingEquiv.toOpposite A).symm.toRingHom

local instance central : IsCentralScalar A Ω[A⁄k] := ⟨fun _ _ => rfl⟩

variable (A k)

/-- First order neighbourhood with universal derivation. -/
abbrev JetRing := TrivSqZeroExt A Ω[A⁄k]

def fst : JetRing k A →+* A :=
  (TrivSqZeroExt.fstHom A _ _).toRingHom

def old : A →+* JetRing k A :=
  inlHom _ _

def new : A →+* JetRing k A where
  toFun a := (a, KaehlerDifferential.D k A a)
  map_one' := by ext <;> simp
  map_mul' a b := TrivSqZeroExt.ext rfl ((KaehlerDifferential.D k A).leibniz a b)
  map_zero' := by ext <;> simp
  map_add' _ _ := TrivSqZeroExt.ext rfl (map_add (KaehlerDifferential.D k A) _ _)

/-- Base point. -/
abbrev s : (Sp k).pt A := Sp.pt (algebraMap k A)
abbrev t : (Sp k).pt (JetRing k A) := (s k A).map (old k A)

lemma new_s : (s k A).map (new k A) = t k A := by
  apply Sp.ptEquiv.injective
  change Scheme.pt.toRingHom _ = Scheme.pt.toRingHom _
  simp [t,s]
  exact RingHom.ext fun x => TrivSqZeroExt.ext rfl ((KaehlerDifferential.D k A).map_algebraMap x)

lemma fst_old : (fst k A).comp (old k A) = .id A := RingHom.ext fun _ => rfl

lemma fst_new : (fst k A).comp (new k A) = .id A := RingHom.ext fun _ => rfl

lemma fst_t : (t k A).map (fst k A) = s k A := by rw [t, Scheme.pt.map_map, fst_old, Scheme.pt.map_id]

variable {k A}

def delta (x : G.pt (s k A)) : G.pt (t k A) :=
  G.map (new k A) (new_s k A) x - G.map (old k A) rfl x

lemma map_fst (x : G.pt (s k A)) : G.map (fst k A) (fst_t k A) (delta x) = 0 := by
  rw [delta, map_sub, map_map, map_map]
  simp [fst_new, fst_old]

lemma support_delta (x : G.pt (s k A)) (z : Sp (JetRing k A)) :
    (delta x).val.hom z = (0 : G.ratPt).val.support := by
  have mem : z ∈ Set.range (Sp.map (fst k A)) := by
    change PrimeSpectrum (JetRing k A) at z
    change z ∈ Set.range (PrimeSpectrum.comap (fst k A))
    rw [range_comap_of_surjective _ _ (fun a => ⟨old k A a, rfl⟩), PrimeSpectrum.mem_zeroLocus]
    intro a ha
    change TrivSqZeroExt.fst a = 0 at ha
    have : a ^ 2 = 0 := by ext <;> simp [sq,ha]
    exact z.isPrime.mem_of_pow_mem 2 (this.symm ▸ z.asIdeal.zero_mem)
  obtain ⟨z,rfl⟩ := mem
  rw [← Scheme.Hom.comp_apply, ← Scheme.pt.hom_map, ← val_map _ (fst_t k A), map_fst]
  rw [← G.map_zero_val (s := Sp.pt (.id k)) (algebraMap k A) (by simp [s]), Scheme.pt.hom_map,
      Scheme.Hom.comp_apply, Scheme.pt.support]
  exact congrArg _ (Subsingleton.elim ..)

end Invariant

open Invariant

section
attribute [local instance] opModule central

/-- Pullback of the invariant differential to an affine scheme. -/
def invariant [Algebra k A] (ℓ : Dual k G.ratLie) (x : G.pt (Sp.pt (algebraMap k A))) :
    Ω[A⁄k] :=
  TrivSqZeroExt.snd ((delta x).val.ev (exists_coord ℓ).choose)

namespace Invariant

variable [Algebra k A]

/-- From the universal jet to a dual-number jet. -/
def test {p : A →+* B} (v : Ω[A⁄k] →ₛₗ[p] B) : JetRing k A →+* B[ε] where
  toFun a := (p a.fst, v a.snd)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · change p (a + b).fst = p a.fst + p b.fst
      rw [TrivSqZeroExt.fst_add, map_add]
    · change v (a + b).snd = v a.snd + v b.snd
      rw [TrivSqZeroExt.snd_add, map_add]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · change p (a * b).fst = p a.fst * p b.fst
      rw [TrivSqZeroExt.fst_mul, map_mul]
    · change v (a * b).snd = p a.fst * v b.snd + v a.snd * p b.fst
      simp [op_smul_eq_smul, mul_comm]

lemma test_old {p : A →+* B} (v : Ω[A⁄k] →ₛₗ[p] B) :
    (test v).comp (old k A) = (algebraMap B _).comp p := by
  refine RingHom.ext fun a => TrivSqZeroExt.ext rfl (map_zero v)

lemma test_new {p : A →+* B} (v : Ω[A⁄k] →ₛₗ[p] B) (q : A →+* B[ε])
    (h : ∀ a, q a = (p a, v (KaehlerDifferential.D k A a))) :
    (test v).comp (new k A) = q := RingHom.ext fun a => (h a).symm

lemma test_t {p : A →+* B} (v : Ω[A⁄k] →ₛₗ[p] B)
    {r : (Sp k).pt B} (h : (s k A).map p = r) :
    (t k A).map (test v) = thick r := by
  rw [t, Scheme.pt.map_map, test_old, ← Scheme.pt.map_map, h]

lemma test_delta [IsLocalRing B] {p : A →+* B} (v : Ω[A⁄k] →ₛₗ[p] B)
    {r : (Sp k).pt B} (h : (s k A).map p = r)
    (x : G.pt (s k A)) (q : A →+* B[ε]) (hq : (s k A).map q = thick r)
    (hv : ∀ a, q a = (p a, v (KaehlerDifferential.D k A a))) :
    G.map (test v) (test_t v h) (delta x) = (G.dlog r (G.map q hq x)).dualPt := by
  have hr : (red B).comp q = p :=
    RingHom.ext fun a => congrArg TrivSqZeroExt.fst (hv a)
  rw [delta, map_sub, dualPt_dlog]
  unfold liftDual redDual
  simp only [map_map]
  congr 1
  · exact DFunLike.congr_fun (map_congr (test_new v q hv)) x
  · refine DFunLike.congr_fun (map_congr ?_) x
    rw [test_old, hr]

lemma delta_reg (x : G.pt (s k A)) (ℓ : Dual k G.ratLie) :
    G.alg.X.RegOn (Set.range (delta x).val.hom) (exists_coord ℓ).choose := by
  rintro _ ⟨z,rfl⟩
  rw [support_delta]
  exact (exists_coord ℓ).choose_spec.1

end Invariant

variable [Algebra k A]

lemma eval_invariant [IsLocalRing B] (ℓ : Dual k G.ratLie)
    (x : G.pt (Sp.pt (algebraMap k A))) {p : A →+* B} (v : Ω[A⁄k] →ₛₗ[p] B)
    {r : (Sp k).pt B}
    (q : A →+* B[ε]) (hq : (Sp.pt (algebraMap k A)).map q = thick r)
    (hv : ∀ a, q a = (p a, v (KaehlerDifferential.D k A a))) :
    v (invariant ℓ x) = extendDual r ℓ (G.dlog r (G.map q hq x)) := by
  have hr : (red B).comp q = p :=
    RingHom.ext fun a => congrArg TrivSqZeroExt.fst (hv a)
  have h : (s k A).map p = r := by
    rw [← hr, ← Scheme.pt.map_map, s, hq, thick_red]
  change TrivSqZeroExt.snd (test v ((delta x).val.ev (exists_coord ℓ).choose)) = _
  rw [← Scheme.pt.ev_map _ _ (delta_reg x ℓ), Scheme.pt.ev_eq_eval]
  · rw [← val_map _ (test_t v h), test_delta v h x q hq hv, eval_dualPt]
    rfl
  · erw [Scheme.pt.support, Scheme.pt.hom_map, Scheme.Hom.comp_apply]
    exact delta_reg x ℓ _ (Set.mem_range_self _)

lemma lift_invariant [IsLocalRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
    (ℓ : Dual k G.ratLie)
    (x : G.pt (Sp.pt (algebraMap k A))) (D : Derivation k A B)
    {r : (Sp k).pt B}
    (q : A →+* B[ε]) (hq : (Sp.pt (algebraMap k A)).map q = thick r)
    (hv : ∀ a, q a = (algebraMap A B a, D a)) :
    D.liftKaehlerDifferential (invariant ℓ x) =
      extendDual r ℓ (G.dlog r (G.map q hq x)) := by
  let v : Ω[A⁄k] →ₛₗ[algebraMap A B] B :=
    { D.liftKaehlerDifferential with
      map_smul' := fun a b => (map_smul D.liftKaehlerDifferential a b).trans (Algebra.smul_def ..) }
  refine eval_invariant ℓ x v q hq fun a => ?_
  rw [hv]
  simp [v]
  rfl

namespace Invariant

lemma ext_omega {a b : Ω[A⁄k]}
    (h : ∀ (B : Type) [CommRing B] [IsLocalRing B] (p : A →+* B) (v : Ω[A⁄k] →ₛₗ[p] B),
        v a = v b) : a = b := by
  suffices H : (TrivSqZeroExt.inr a : JetRing k A) = TrivSqZeroExt.inr b from
    congrArg TrivSqZeroExt.snd H
  apply Sp.raw_injective
  funext i
  let f := (((Sp _).ptOs i).eval).comp Sp.raw
  let p := f.comp (old k A)
  let v : Ω[A⁄k] →ₛₗ[p] _ :=
    { toFun := fun x => f (TrivSqZeroExt.inr x)
      map_add' := by intros; simp
      map_smul' := fun a b => by
        show f (TrivSqZeroExt.inr _) = f (TrivSqZeroExt.inl _) * _
        rw [← TrivSqZeroExt.inl_mul_inr, map_mul] }
  rw [← Scheme.pt.eval_ptOs i (Sp.raw (TrivSqZeroExt.inr a)),
    ← Scheme.pt.eval_ptOs i (Sp.raw (TrivSqZeroExt.inr b))]
  exact h _ p v

/-- Local tangent vector. -/
def tangent {p : A →+* B} (v : Ω[A⁄k] →ₛₗ[p] B) : A →+* B[ε] :=
  (test v).comp (new k A)

lemma tangent_s {p : A →+* B} (v : Ω[A⁄k] →ₛₗ[p] B) :
    (s k A).map (tangent v) = thick ((s k A).map p) := by
  rw [tangent, ← Scheme.pt.map_map, new_s]
  exact test_t v rfl

lemma eval [IsLocalRing B] (ℓ : Dual k G.ratLie) (x : G.pt (s k A))
    {p : A →+* B} (v : Ω[A⁄k] →ₛₗ[p] B) :
    v (invariant ℓ x) =
      extendDual _ ℓ (G.dlog _ (G.map _ (tangent_s v) x)) :=
  eval_invariant _ _ _ _ _ (fun _ => rfl)

end Invariant

lemma invariant_add (ℓ : Dual k G.ratLie) (x y : G.pt (Sp.pt (algebraMap k A))) :
    invariant ℓ (x + y) = invariant ℓ x + invariant ℓ y := by
  apply ext_omega
  intros
  simp [eval]

lemma invariant_add_form (ℓ m : Dual k G.ratLie) (x : G.pt (Sp.pt (algebraMap k A))) :
    invariant (ℓ + m) x = invariant ℓ x + invariant m x := by
  apply ext_omega
  intros
  simp [eval]

lemma invariant_smul_form (c : k) (ℓ : Dual k G.ratLie) (x : G.pt (Sp.pt (algebraMap k A))) :
    invariant (c • ℓ) x = c • invariant ℓ x := by
  apply ext_omega
  intros
  rw [← IsScalarTower.algebraMap_smul A c (invariant ℓ x), LinearMap.map_smulₛₗ,
    eval, eval, LinearMap.map_smulₛₗ]
  simp [s]

lemma invariant_pt (f : G ⟶ H) (ℓ : Dual k H.ratLie) (x : G.pt (Sp.pt (algebraMap k A))) :
    invariant ℓ (f.pt _ x) = invariant (ℓ.comp (f.d _)) x := by
  apply ext_omega
  intros
  rw [eval, eval, ← f.naturality, dlog_pt, extendDual_d]
  rfl

lemma invariant_map [Algebra k B] (φ : A →+* B) (h : (Sp.pt (algebraMap k A)).map φ =
    Sp.pt (algebraMap k B)) (u : Ω[A⁄k] →ₛₗ[φ] Ω[B⁄k])
    (hu : ∀ a, u (KaehlerDifferential.D k A a) = KaehlerDifferential.D k B (φ a))
    (ℓ : Dual k G.ratLie) (x : G.pt (Sp.pt (algebraMap k A))) :
    invariant ℓ (G.map φ h x) = u (invariant ℓ x) := by
  apply ext_omega
  intro C _ _ p v
  rw [eval, map_map]
  have : RingHomCompTriple φ p (p.comp φ) := ⟨rfl⟩
  let w := v.comp (σ₁₃ := p.comp φ) u
  change _ = w (invariant ℓ x)
  refine (eval_invariant _ _ w _ _ (fun a => ?_)).symm
  dsimp [w]
  rw [hu]
  rfl

lemma map_invariant [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (ℓ : Dual k G.ratLie) (x : G.pt (Sp.pt (algebraMap k A))) :
    KaehlerDifferential.map k k A B (invariant ℓ x) =
      invariant ℓ (G.map (algebraMap A B) (by simp [IsScalarTower.algebraMap_eq k A B]) x) := by
  let u : Ω[A⁄k] →ₛₗ[algebraMap A B] Ω[B⁄k] :=
    { KaehlerDifferential.map k k A B with
      map_smul' := fun a b => (map_smul (KaehlerDifferential.map k k A B) a b).trans
        (IsScalarTower.algebraMap_smul B _ _).symm }
  exact (invariant_map _ _ u (KaehlerDifferential.map_D k k A B) ℓ x).symm

end

end OAI.NumberTheory.Transcendence.AGp

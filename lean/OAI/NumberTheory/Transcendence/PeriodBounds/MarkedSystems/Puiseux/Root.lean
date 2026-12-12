module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.RootCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Normalization across a puncture

A chart `D : Tab A` is a neighborhood of zero on the affine line over `A`.
A homomorphism `f : B →+* D.L` gives a map from the punctured neighborhood
to the base of the finite étale algebra `F` over `B`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open LaurentSeries
open scoped TensorProduct

def qUnit (z : ℂ) : ℂˣ := Units.mk0 _ (q_ne z)

namespace Tab

variable {A B : Type} [CommRing A] [CommRing B] (D : Tab A)

section Point

variable {S : Type*} [CommRing S] (x : A →+* S) (n : ℕ+)

open PowerSeries

/-- Arc at x with w ↦ X^n. -/
def jet : D.R →+* S⟦X⟧ :=
  D.ptHom (C.comp x) (X ^ (n : ℕ)) (by
    rw [isUnit_iff_constantCoeff, Polynomial.hom_eval₂, map_pow,
      constantCoeff_X, zero_pow n.pos.ne']
    exact D.clear_zero _)

@[simp] lemma jet_w : D.jet x n D.w = X ^ (n : ℕ) := D.ptHom_w ..

@[simp] lemma jet_base (a : A) :
    D.jet x n (algebraMap A _ a) = C (x a) := by rw [jet, ptHom_base, RingHom.comp_apply]

lemma jet_const :
    constantCoeff.comp (D.jet x n) = D.ptHom x 0 (D.clear_zero x) := by
  apply D.extR <;> simp [n.pos.ne']

/-- Punctured arc at x with w ↦ X^n. -/
def mer : D.L →+* S⸨X⸩ :=
  D.extend ((algebraMap _ _).comp (D.jet x n)) (by
    rw [RingHom.comp_apply, jet_w, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit X).pow _)

lemma mer_R (r : D.R) :
    D.mer x n (algebraMap D.R _ r) = algebraMap _ _ (D.jet x n r) := by
  rw [mer, extend_apply, RingHom.comp_apply]

@[simp] lemma mer_z :
    D.mer x n D.z = (algebraMap S⟦X⟧ _ X) ^ (n : ℕ) := by
  rw [z, mer_R, jet_w, map_pow]

@[simp] lemma mer_base (a : A) :
    D.mer x n (algebraMap A _ a) = algebraMap S _ (x a) := by
  rw [IsScalarTower.algebraMap_apply A D.R, mer_R, jet_base,
    IsScalarTower.algebraMap_apply S S⟦X⟧]
  rfl
end Point

variable (f : B →+* D.L) (F : Type) [CommRing F] [Algebra B F]

/-- `e` kills inertia: each Puiseux solution (using representatives of
arbitrary denominator n) returns to itself under e turns of the parameter.
Based at x, solutions for F along the punctured arc w=X composed with f.
-/
def HasInertiaBoundAt (x : A →+* ℂ) (e : ℕ+) : Prop :=
  ∀ (n : ℕ+) (u : Sol ((D.mer x n).comp f) F) (a : F),
    rescale (qUnit ((e : ℕ) / (n : ℕ) : ℂ)) (u a) = u a

/-- `e` kills inertia at the generic points (one realization over each
component suffices). -/
def Mild (e : ℕ+) : Prop :=
  ∀ p ∈ minimalPrimes A, ∃ x : A →+* ℂ, RingHom.ker x = p ∧ D.HasInertiaBoundAt f F x e

/-- Pullback of the cover F along f, tensor wrapper. -/
def Pull : Type :=
  letI := f.toAlgebra
  D.L ⊗[B] F

instance : CommRing (D.Pull f F) :=
  inferInstanceAs (letI := f.toAlgebra; CommRing (D.L ⊗[B] F))

instance : Algebra D.L (D.Pull f F) :=
  inferInstanceAs (letI := f.toAlgebra; Algebra D.L (D.L ⊗[B] F))

instance : Algebra D.R (D.Pull f F) :=
  Algebra.compHom _ (algebraMap D.R D.L)

instance : IsScalarTower D.R D.L (D.Pull f F) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance [Module.Finite B F] : Module.Finite D.L (D.Pull f F) :=
  inferInstanceAs (letI := f.toAlgebra; Module.Finite D.L (D.L ⊗[B] F))

instance [Algebra.Etale B F] : Algebra.Etale D.L (D.Pull f F) :=
  inferInstanceAs (letI := f.toAlgebra; Algebra.Etale D.L (D.L ⊗[B] F))

/-- Structure map of the pullback. -/
def inc : F →+* D.Pull f F :=
  letI := f.toAlgebra
  Algebra.TensorProduct.includeRight.toRingHom

lemma inc_base (b : B) :
    D.inc f F (algebraMap B F b) = algebraMap D.L _ (f b) := by
  let := f.toAlgebra
  exact (Algebra.TensorProduct.includeRight.commutes b).trans
    (IsScalarTower.algebraMap_apply B D.L (D.L ⊗[B] F) _)

def pullSol {K : Type*} [CommRing K] (x : D.L →+* K) :
    Sol x (D.Pull f F) ≃ Sol (x.comp f) F :=
  letI := f.toAlgebra
  Sol.tensorEquiv

@[simp] lemma pullSol_apply {K : Type*} [CommRing K] (x : D.L →+* K)
    (u : Sol x (D.Pull f F)) (a : F) :
    D.pullSol f F x u a = u (D.inc f F a) := rfl

/-- Integral closure in the pullback. -/
abbrev Cap := integralClosure D.R (D.Pull f F)

instance away_cap [Module.Finite B F] :
    IsLocalization.Away (algebraMap D.R (D.Cap f F) D.w) (D.Pull f F) := by
  apply IsLocalization.Away.mk
  · rw [← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply D.R D.L (D.Pull f F)]
    exact D.z_unit.map _
  · intro b
    obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsIntegral.of_finite D.L b)
      |>.exists_multiple_integral_of_isLocalization (.powers D.w) b
    refine ⟨n, ⟨_, h⟩, ?_⟩
    change _ = D.w ^ n • b
    rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def, map_pow, mul_comm]
  · intro a b h
    exact ⟨0, by rw [show a = b from Subtype.ext h]⟩

instance capPushout [Module.Finite B F] :
    Algebra.IsPushout D.R D.L (D.Cap f F) (D.Pull f F) := by
  rw [Algebra.IsPushout.comm, ← Algebra.isLocalization_iff_isPushout (.powers D.w) D.L,
    Algebra.algebraMapSubmonoid, Submonoid.map_powers]
  exact D.away_cap f F

/-- Normalization across w=0 gives a finite étale extension
(see also `away_cap`, `capPushout` for its localization). -/
structure Healed : Prop where
  finite : Module.Finite D.R (D.Cap f F)
  etale : Algebra.Etale D.R (D.Cap f F)

end Tab

/-- The root extension assertion.

Setup: A smooth ℚ-algebra; D a chart over A, i.e. line open cut
out by inverting d, including zero section. Consider finite étale
covers F of Spec B and maps to Spec B from the punctured D.
Includes the tautological case B=D.L.

* The chart is regular (so also after taking roots of its coordinate).
* For any finite étale cover, a power kills inertia along 0 on the chart.
* After a power killing inertia generically, inertia is trivial and the
  normalization is finite étale.
* Torsor case: any exponent killing the group kills inertia.
* Smooth-center case: if the map to Spec B already defined at w=0, inertia
  is trivial.
-/
class RootLaw : Prop where
  regular {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (D : Tab A) : IsRegularRing D.R
  generic {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (p : Ideal A) (hp : p ∈ minimalPrimes A) :
    ∃ x : A →+* ℂ, RingHom.ker x = p
  exists_mild {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.L)
    (F : Type) [CommRing F] [Algebra B F] [Module.Finite B F] [Algebra.Etale B F] :
    ∃ e, D.Mild f F e
  root {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.L)
    (F : Type) [CommRing F] [Algebra B F] [Module.Finite B F] [Algebra.Etale B F]
    (e : ℕ+) (h : D.Mild f F e) : (D.pow e).Mild ((D.toPow e).comp f) F 1
  heal {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.L)
    (F : Type) [CommRing F] [Algebra B F] [Module.Finite B F] [Algebra.Etale B F]
    (h : D.Mild f F 1) : D.Healed f F
  mild_every {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.L)
    (F : Type) [CommRing F] [Algebra B F] [Module.Finite B F] [Algebra.Etale B F]
    (h : D.Mild f F 1) (x : A →+* ℂ) : D.HasInertiaBoundAt f F x 1
  mild_torsor {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.L)
    {G : Type} [Group G] [Finite G] (F : Torsor B G) (e : ℕ+) (h : ∀ g : G, g ^ (e : ℕ) = 1) :
    D.Mild f F e
  cap_torsor_sol {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.L)
    {G : Type} [Group G] [Finite G] (F : Torsor B G) (x : D.R →+* ℂ) :
    Nonempty (Sol x (D.Cap f F))
  mild_smooth {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.R)
    (F : Type) [CommRing F] [Algebra B F] [Module.Finite B F] [Algebra.Etale B F] :
    D.Mild ((algebraMap D.R D.L).comp f) F 1

lemma RootLaw.heal_pow [RootLaw]
    {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (D : Tab A) {B : Type} [CommRing B] (f : B →+* D.L)
    (F : Type) [CommRing F] [Algebra B F] [Module.Finite B F] [Algebra.Etale B F]
    (e : ℕ+) (h : D.Mild f F e) :
    (D.pow e).Healed ((D.toPow e).comp f) F :=
  RootLaw.heal _ _ _ (RootLaw.root D f F e h)

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

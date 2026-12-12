module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Comparison
public import OAI.NumberTheory.Transcendence.Curves.Scheme.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Log.SecBC
public import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler
import OAI.NumberTheory.Transcendence.Geo.Log.SecInto
import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms

/-!
# Degree-one de Rham bridge

Reconciles the concrete affine `Curves.HdR` with the hypercohomology model
`Geo.N`. A degree-one differential calculation with the existing derived
comparison on affine schemes; also records that every regular differential
gives a cycle.

We use the ordinary ring-to-sections map (`spCoord`, over the identity
square of aff(k,A) → Sp k); thus these are literally the classes of forms.
See `HdR.exists_equiv`. Also records field descent for a path-frame form basis.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry SFT Opposite KaehlerDifferential

namespace OAI.NumberTheory.Transcendence.Curves.HdR

open Geo LogFam

attribute [local irreducible]
  DiffSpace.sections DiffSpace.derived DiffSpace.into space Map.space spaceScalar

variable (k A : Type) [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]

local notation "X" => aff k A
local notation "Z" => Functor.obj (ofSFT _) X
local notation "sects" => Functor.obj (NΓ k) (op X)
local notation "rdA" => rd (algebraMap k A)

def readOmega : Ω[A⁄k] ≃ₗ[A] (rdA).Omega :=
  Diff.ordEquiv (Prelog.trivHom (Prelog.triv A) (algebraMap k A))

omit [SmoothCurve k A] in
lemma readOmega_D (a : A) : readOmega k A (D k A a) = (rdA).dx a :=
  Diff.ordEquiv_D (Prelog.trivHom (Prelog.triv A) (algebraMap k A)) a

def coord : (Z).RingCoord ⊤ (algebraMap k A) :=
  (Z).spCoord _ (𝟙 (Sp k)) (𝟙 (Sp A))
    ((Category.comp_id (X).π).trans (Category.id_comp _).symm)

def sectionMap : (rdA).cdga.cx.Hom sects := (coord k A).toSec

lemma sectionMap_bij (i : ℤ) : Function.Bijective ((sectionMap k A).f i) :=
  let : IsIso (𝟙 (Sp k)) := IsIso.id _
  let : IsIso (𝟙 (Sp A)) := IsIso.id _
  (affineModel_spCoord Z (algebraMap k A) (𝟙 (Sp k)) (𝟙 (Sp A))
    ((Category.comp_id (X).π).trans (Category.id_comp _).symm)
    (LogSch.unitsMap_strict (X).π)).toSec_bij i

lemma sectionMap_smul (i : ℤ) (r : k) (x : (rdA).cdga.Piece i) :
    (sectionMap k A).f i (algebraMap k A r • x) = r • (sectionMap k A).f i x :=
  spCoord_toSec_smul («X» := Z) (algebraMap k A) (𝟙 (Sp k)) _ _ _ _ _

/-- The regular differential as global differential form. -/
def form : Ω[A⁄k] →ₗ[k] (sects).E 1 where
  toFun w := (sectionMap k A).f 1 ((rdA).gen (readOmega k A w))
  map_add' := by intros; rw [map_add, map_add, map_add]
  map_smul' r w := by
    rw [← IsScalarTower.algebraMap_smul A, map_smul, map_smul, sectionMap_smul]
    rfl

lemma form_bij : Function.Bijective (form k A) :=
  (sectionMap_bij k A 1).comp ((rdA).gen.bijective.comp (readOmega k A).bijective)

def fn (a : A) : (sects).E 0 := (sectionMap k A).f 0 ((rdA).base a)

lemma fn_bij : Function.Bijective (fn k A) :=
  (sectionMap_bij k A 0).comp (rdA).base.bijective

lemma form_D (a : A) :
    form k A (D k A a) = (sects).d (i := 0) (j := 1) (by decide) (fn k A a) := by
  unfold fn
  rw [Cx.Hom.comm]
  change (sectionMap k A).f 1 ((rdA).gen (readOmega k A _)) =
    (sectionMap k A).f 1 ((rdA).cdga.diff (show 0 + 1 = (1 : ℤ) from rfl) _)
  rw [readOmega_D, Diff.diff_base, Diff.gen_dx]

lemma cycle (b : (sects).E 1) : (sects).Cycle b := by
  have := SmoothCurve.smooth_aff k A
  have := NΓ_subsingleton_high X (i := 1 + 1)
    (fun x => by rw [SmoothCurve.rdim_aff]; decide)
  exact Subsingleton.elim _ _

def secClass : Ω[A⁄k] →ₗ[k] (sects).H 1 where
  toFun w := (sects).cl (form k A w)
  map_add' _ _ := by rw [map_add]; exact Cx.cl_add (cycle ..) (cycle ..)
  map_smul' _ _ := by rw [map_smul]; exact Cx.cl_smul _ (cycle ..)

lemma secClass_surj : Function.Surjective (secClass k A) := by
  intro x
  obtain ⟨y, -, rfl⟩ := Cx.cl_surj x
  obtain ⟨w, rfl⟩ := (form_bij k A).surjective y
  exact ⟨w, rfl⟩

lemma secClass_ker :
    LinearMap.range (D k A).toLinearMap = LinearMap.ker (secClass k A) := by
  ext w
  change (∃ a, D k A a = w) ↔ (sects).cl (form k A w) = 0
  rw [Cx.cl_eq_zero (cycle ..), Cx.bdry_iff (i := 0) (j := 1) (by decide),
    (fn_bij k A).surjective.exists]
  simp_rw [← form_D, (form_bij k A).injective.eq_iff]

/-- Bridge the concrete curve quotient to the degree-one cohomology
of the derived algebraic de Rham sections. -/
theorem exists_equiv :
    ∃ e : HdR k A ≃ₗ[k] ((N k).obj (op X)).H 1,
      ∀ w : Ω[A⁄k], e (classOf k A w) =
        ((N k).obj (op X)).cl (((Ninto k).app (op X)).f 1 (form k A w)) := by
  let L : (sects).H 1 →ₗ[k] ((N k).obj (op X)).H 1 :=
    { ((Ninto k).app (op X)).H 1 with map_smul' := (Ninto_linear (op X)).H_smul }
  refine ⟨(Submodule.quotEquivOfEq _ _ (secClass_ker k A)).trans
    (((secClass k A).quotKerEquivOfSurjective (secClass_surj k A)).trans
      (.ofBijective L (Ninto_qiso_affine X 1))), fun w => ?_⟩
  exact ((Ninto k).app (op X)).H_cl (cycle k A (form k A w))

end OAI.NumberTheory.Transcendence.Curves.HdR

namespace OAI.NumberTheory.Transcendence.Curves.IsFormBasis

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {α : Type*}

theorem baseChange_iff (ω : α → Ω[A⁄k])
    {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    (f : A →ₐ[k] B) (hf : IsBaseChange K (HdR.mapTo K f)) :
    IsFormBasis (fun i => omegaMapTo K f (ω i)) ↔ IsFormBasis ω := by
  refine ⟨fun h => ⟨LinearIndependent.of_comp (HdR.mapTo K f) ?_, ?_⟩,
    fun h => h.baseChange f hf⟩
  · apply LinearIndependent.restrict_scalars (K := K)
    · simpa only [Algebra.smul_def, mul_one] using (algebraMap k K).injective
    · simpa only [Function.comp_def, HdR.mapTo_classOf] using h.independent
  · apply Submodule.baseChange_injective (A := K)
    rw [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp,
      ← (h.basis.map hf.equiv.symm).span_eq]
    refine congrArg (fun g => Submodule.span K (Set.range g)) (funext fun i => ?_)
    rw [Module.Basis.map_apply, h.basis_apply, ← HdR.mapTo_classOf, hf.equiv_symm_apply]
    rfl

theorem tensor_iff (K : Type) [Field K] [Algebra k K] (ω : α → Ω[A⁄k]) :
    IsFormBasis (fun i =>
      omegaMapTo K (Algebra.TensorProduct.includeRight : A →ₐ[k] TensorProduct k K A) (ω i)) ↔
      IsFormBasis ω :=
  baseChange_iff ω _ (HdR.isBaseChange_tensor ..)

end OAI.NumberTheory.Transcendence.Curves.IsFormBasis

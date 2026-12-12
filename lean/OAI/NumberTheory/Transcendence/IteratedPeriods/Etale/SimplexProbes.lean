module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.ProbeCohomology
public import OAI.NumberTheory.Transcendence.Geo.Betti.Basic
public import Mathlib.Analysis.Convex.StdSimplex

/-!
# Simplex probes for singular cochains

A simplex supplies the pointed probe used to assemble compatible cochains.
The construction also applies to the pullback of a space over the base.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open CategoryTheory Betti SpaceOver

variable {B L : Type} [TopologicalSpace B] [TopologicalSpace L]
  {U V : SpaceOver B} {n : ℕ}

abbrev simplexProbe (s : C(simplex n, B)) : PointedProbe B where
  space := ⟨simplex n, s⟩
  compact := inferInstanceAs (CompactSpace (simplex n))
  hausdorff := inferInstanceAs (T2Space (simplex n))
  point := vertex 0
  collapses := by
    apply Collapses.convex
    refine fun f hf g hg a b ha hb hab => ⟨fun i => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha (hf.1 i)) (mul_nonneg hb (hg.1 i))
    · simp_rw [Pi.add_apply, Pi.smul_apply]
      rwa [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hf.2, hg.2,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one]

/-- Chosen lifts of any simplex to a simplex over itself. -/
structure SimplexLifts (Y : SpaceOver B ⥤ TopCat.{0}) where
  π (S : SpaceOver B) {k : ℕ} (σ : C(simplex k, Y.obj S)) : C(simplex k, S.X)
  π_map {S T : SpaceOver B} (f : S ⟶ T) {k : ℕ} (σ : C(simplex k, Y.obj S)) :
    π T ((Y.map f).hom.comp σ) = f.hom.comp (π S σ)
  cast {S : SpaceOver B} {k : ℕ} (σ : C(simplex k, Y.obj S))
    (s : C(simplex k, B)) (e : S.π.comp (π S σ) = s) :
    C(simplex k, Y.obj (simplexProbe s).space)
  cast_ok {S : SpaceOver B} {k : ℕ} (σ : C(simplex k, Y.obj S)) :
    (Y.map (⟨π S σ, fun _ => rfl⟩ :
      (simplexProbe (S.π.comp (π S σ))).space ⟶ S)).hom.comp (cast σ _ rfl) = σ

  cast_map {S T : SpaceOver B} (f : S ⟶ T) {k : ℕ} (σ : C(simplex k, Y.obj S)) (e) :
    cast ((Y.map f).hom.comp σ) _ e = cast σ _ rfl

abbrev probeNaturalTransformation (s : C(B, L)) (f : U ⟶ V) :
    probe (s.comp U.π) ⟶ probe (s.comp V.π) :=
  probeMap _ _ f.hom (fun t => congrArg s (f.over t))

abbrev pullbackProbeFunctor (s : C(B, L)) (Z : SpaceOver L) : SpaceOver B ⥤ TopCat.{0} where
  obj S := (probe (s.comp S.π)).obj Z
  map f := (probeNaturalTransformation s f).app Z
  map_id _ := rfl
  map_comp _ _ := rfl

def forgetLifts (B : Type) [TopologicalSpace B] : SimplexLifts (SpaceOver.forget B) where
  π _ {_} σ := σ
  π_map _ _ _ := rfl
  cast _ _ _ := .id _
  cast_ok _ := rfl
  cast_map _ _ _ _ := rfl

def pullbackLifts (s : C(B, L)) (Z : SpaceOver L) : SimplexLifts (pullbackProbeFunctor s Z) where
  π _ {_} σ := ⟨_, (continuous_subtype_val.comp σ.continuous).snd⟩
  π_map _ _ _ := rfl
  cast σ _ e := ⟨fun x => ⟨((σ x).val.1, x), (σ x).property.trans
    (congrArg s (DFunLike.congr_fun e x))⟩,
    (((continuous_subtype_val.comp σ.continuous).fst).prodMk continuous_id).subtype_mk _⟩
  cast_ok _ := rfl
  cast_map _ _ _ _ := rfl

abbrev singularProbeComplex (Y : SpaceOver B ⥤ TopCat.{0}) (M : Type) [AddCommGroup M] : ProbeComplex B where
  complex U := cochain M (Y.obj U)
  restrict f := pull M (Y.map f).hom
  restrict_id U := by rw [Y.map_id]; exact pull_id
  restrict_comp f g := by rw [Y.map_comp]; exact pull_comp _ _

namespace SimplexLifts

variable {Y : SpaceOver B ⥤ TopCat.{0}} (T : SimplexLifts Y) (M : Type) [AddCommGroup M]

def simplexProbeHom (σ : C(simplex n, Y.obj U)) (s : C(simplex n, B))
    (e : U.π.comp (T.π U σ) = s) : (simplexProbe s).space ⟶ U :=
  ⟨T.π U σ, DFunLike.congr_fun e⟩

attribute [local implicit_reducible] sing SS.Gen

def assembleSimplexCochains (U : SpaceOver B) (n : ℕ) :
    (singularProbeComplex Y M).ProbeValues U (.ofNat n) →+ (cochain M (Y.obj U)).E (.ofNat n) where
  toFun x := fun σ =>
    Betti.eval n rfl (x (simplexProbe _) (T.simplexProbeHom σ _ rfl)) (T.cast σ _ rfl)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma eval_assembleSimplexCochains (σ : C(simplex n, Y.obj U)) (s : C(simplex n, B))
    (e : U.π.comp (T.π U σ) = s) (x) :
    Betti.eval n rfl (T.assembleSimplexCochains M U n x) σ =
      Betti.eval n rfl (x (simplexProbe s) (T.simplexProbeHom σ s e)) (T.cast σ s e) := by cases e; rfl

def decomposition : ∀ i, (singularProbeComplex Y M).SectionDecomposition i
  | .ofNat n => {
    assemble S := T.assembleSimplexCochains M S n
    assemble_restrictToProbes S x := eval_ext n rfl fun σ =>
      congrArg (Betti.eval n rfl x) (T.cast_ok σ)
    restrict_assemble {S Z} f x := eval_ext n rfl fun σ => by
      change Betti.eval n rfl (T.assembleSimplexCochains M Z n x) ((Y.map f).hom.comp σ) =
        Betti.eval n rfl (x (simplexProbe _) (T.simplexProbeHom σ _ rfl ≫ f)) (T.cast σ _ rfl)
      have e : Z.π.comp (T.π Z ((Y.map f).hom.comp σ)) = S.π.comp (T.π S σ) := by
        rw [π_map]
        exact ContinuousMap.ext fun _ => f.over _
      rw [T.eval_assembleSimplexCochains _ _ _ e, cast_map, show T.simplexProbeHom _ _ e = T.simplexProbeHom σ _ rfl ≫ f from
        SpaceOver.Hom.ext (T.π_map f σ)] }
  | .negSucc n => {
    assemble _ := 0
    assemble_restrictToProbes _ _ := (Betti.isGE (.negSucc n) (by omega)).elim _ _
    restrict_assemble _ _ := map_zero _ }

end SimplexLifts
end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

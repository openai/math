module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Space
import Mathlib.AlgebraicGeometry.StructureSheaf

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

noncomputable section

open TopologicalSpace CategoryTheory
open AlgebraicGeometry

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Opens of Spec. -/
abbrev SpecOpen (R : Type) [CommRing R] := Opens (PrimeSpectrum R)

/-- Preimage of an open. -/
abbrev preim (φ : R →+* S) : SpecOpen R → SpecOpen S :=
  Opens.comap ⟨_, PrimeSpectrum.continuous_comap φ⟩

theorem preim_id (U : SpecOpen R) : preim (.id R) U = U := rfl

theorem preim_comp (φ : R →+* S) (ψ : S →+* T) (U : SpecOpen R) :
    preim (ψ.comp φ) U = preim ψ (preim φ U) := rfl

theorem preim_mono (φ : R →+* S) : Monotone (preim φ) := fun _ _ h _ hx => h hx

/-- Regular functions on an open of Spec, via Mathlib's structure sheaf. -/
def Reg (U : SpecOpen R) : Type := (Spec.structureSheaf R).obj.obj (.op U)

namespace Reg

@[no_expose] instance (U : SpecOpen R) : CommRing (Reg U) := by unfold Reg; infer_instance
@[no_expose] instance (U : SpecOpen R) : Algebra R (Reg U) :=
  StructureSheaf.openAlgebra R (.op U)

instance (x : R) : IsLocalization.Away x (Reg (PrimeSpectrum.basicOpen x)) :=
  StructureSheaf.IsLocalization.to_basicOpen R x

theorem top_bijective : Function.Bijective (algebraMap R (Reg (⊤ : SpecOpen R))) :=
  StructureSheaf.algebraMap_obj_top_bijective (R := R)

variable {U U' : SpecOpen R} {V : SpecOpen S} {W : SpecOpen T}

/-- Restriction of regular functions. -/
def res (h : U' ≤ U) : Reg U →ₐ[R] Reg U' :=
  { ((Spec.structureSheaf R).obj.map (homOfLE h).op).hom with commutes' := fun _ => rfl }

/-- Map on regular functions. -/
def map (φ : R →+* S) (h : V ≤ preim φ U) : Reg U →+* Reg V :=
  StructureSheaf.comap φ U V h

theorem map_id (h : U' ≤ preim (.id R) U) :
    map (.id R) h = (res (show U' ≤ U from h)).toRingHom :=
  StructureSheaf.comap_id_eq_map U U' (homOfLE h)

@[simp] theorem res_refl_apply (x : Reg U) : res le_rfl x = x := by
  exact rfl

theorem map_map (φ : R →+* S) (ψ : S →+* T)
    (h : V ≤ preim φ U) (h' : W ≤ preim ψ V) (x : Reg U) :
    map ψ h' (map φ h x) = map (ψ.comp φ) (h'.trans (preim_mono ψ h)) x :=
  DFunLike.congr_fun (StructureSheaf.comap_comp φ ψ U V W h h').symm x

theorem res_map {V' : SpecOpen S} (φ : R →+* S) (h : V ≤ preim φ U) (h' : V' ≤ V) (x : Reg U) :
    res h' (map φ h x) = map φ (h'.trans h) x := by
  have H := map_map φ (.id S) h (show V' ≤ _ from h') x
  rw [map_id] at H
  exact H

theorem map_res (φ : R →+* S) (h : U' ≤ U) (h' : V ≤ preim φ U') (x : Reg U) :
    map φ h' (res h x) = map φ (h'.trans (preim_mono φ h)) x := by
  have H := map_map (.id R) φ (show U' ≤ _ from h) h' x
  rw [map_id] at H
  exact H

theorem res_res {U'' : SpecOpen R} (h : U' ≤ U) (h' : U'' ≤ U') (x : Reg U) :
    res h' (res h x) = res (h'.trans h) x := by exact rfl

@[simp] theorem map_algebraMap (φ : R →+* S) (h : V ≤ preim φ U) (a : R) :
    map φ h (algebraMap R (Reg U) a) = algebraMap S (Reg V) (φ a) := by
  have e : map φ le_rfl (algebraMap R (Reg U) a) = algebraMap S (Reg (preim φ U)) (φ a) :=
    StructureSheaf.toOpen_comp_comap_apply φ U a
  rw [← res_map φ le_rfl h, e, AlgHom.commutes]

theorem map_smul (φ : R →+* S) (h : V ≤ preim φ U) (a : R) (x : Reg U) :
    map φ h (a • x) = φ a • map φ h x := by
  simp [Algebra.smul_def]

theorem glue {ι : Type*} (V : ι → SpecOpen R) (h : ∀ i, V i ≤ U)
    (hc : U ≤ ⨆ i, V i) (x : ∀ i, Reg (V i))
    (hx : ∀ i j, res (show V i ⊓ V j ≤ _ from inf_le_left) (x i) =
      res inf_le_right (x j)) :
    ∃! y, ∀ i, res (h i) y = x i :=
  TopCat.Sheaf.existsUnique_gluing' (Spec.structureSheaf R) V U
    (fun i => homOfLE (h i)) hc x hx

theorem cover_ext {ι : Type*} (V : ι → SpecOpen R) (h : ∀ i, V i ≤ U)
    (hc : U ≤ ⨆ i, V i) {x y : Reg U}
    (he : ∀ i, res (h i) x = res (h i) y) : x = y :=
  (glue V h hc (fun i => res (h i) y) (fun _ _ => by rw [res_res, res_res])).unique he
    (fun _ => rfl)

end Reg

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

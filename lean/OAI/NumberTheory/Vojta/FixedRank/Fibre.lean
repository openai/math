module

public import OAI.NumberTheory.Vojta.FixedRank.Statements
public import OAI.NumberTheory.Vojta.Comparison.LineBundle
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Vojta.Geometry.Comparison.TensorProduct

/-! # Fibre bases that compute section values by evaluation -/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules (pullback pullbackPushforwardAdjunction)
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.FixedRank

open Comparison
open Geometry (lineMeaning)
open Geometry.Bridge (sheaf)

variable {X Y : Scheme.{0}} {R : Type} [CommRing R]
variable {M N : X.Modules} {U : X.Opens}

lemma pull_app (f : Y ⟶ X) (φ : M ⟶ N) (s : Γ(M, U)) :
    ((pullback f).map φ).app _ (pull f s) = pull f (φ.app U s) :=
  congrArg (fun g => g.app U s) ((pullbackPushforwardAdjunction f).unit.naturality φ).symm

lemma fibre_smul {x : sp R ⟶ X} (r : R) (v : Fibre M x) :
    r • v = (Scheme.ΓSpecIso (.of R)).inv r • v := by
  change ((Scheme.ΓSpecIso _).inv ≫ (sp R).presheaf.map (𝟙 _)) r • v = _
  erw [(sp R).presheaf.map_id, Category.comp_id]

variable {L : X.Line}

/-- Represent a pullback. -/
lemma pull_rep (f : Y ⟶ X) (e : M ≅ sheaf L) :
    ∃ d : pb f M ≅ sheaf (f.lineMap L),
      ∀ U (s : Γ(M, U)) y, f y ∈ U → raw d (pull f s) y = f.rawMap (raw e s) y := by
  obtain ⟨p, hp⟩ := lineMeaning.pullback f L
  refine ⟨(pullback f).mapIso e ≪≫ p, fun U s y hy => ?_⟩
  erw [raw_eval _ (pull f s) y hy, Scheme.Hom.rawMap_apply, raw_eval _ _ _ hy]
  refine Eq.trans ?_ (hp _ _ _ hy)
  erw [Adjunction.homEquiv_unit]
  change Geometry.Bridge.eval _ (p.hom.app _ (((pullback f).map e.hom).app _ (pull f s))) y hy = _
  erw [pull_app]
  rfl

variable [IsLocalRing R]

open IsLocalRing

private lemma fibre_germ_bijective (A : (sp R).Modules) :
    Function.Bijective (A.presheaf.germ ⊤ (closedPoint R) trivial) := by
  constructor
  · intro s t h
    obtain ⟨V, hv, i, j, eq⟩ := A.presheaf.germ_eq _ _ _ _ _ h
    obtain rfl := (closedPoint_mem_iff _).mp hv
    change A.presheaf.map (𝟙 _) s = A.presheaf.map (𝟙 _) t at eq
    erw [A.presheaf.map_id] at eq
    exact eq
  · intro a
    obtain ⟨V, hv, h⟩ := A.presheaf.exists_germ_eq a
    obtain rfl := (closedPoint_mem_iff _).mp hv
    exact h

lemma exists_basis (e : M ≅ sheaf L) (x : X.pt R) :
    ∃ c : Fibre M x.hom ≃ₗ[R] R, ∀ U (s : Γ(M, U)) h,
      c (value s x.hom h) = x.eval (raw e s) := by
  obtain ⟨d, hd⟩ := pull_rep x.hom e
  let g := (pb x.hom M).presheaf.germ ⊤ (closedPoint R) trivial
  let b := coord d (closedPoint R)
  let i : O (X := sp R) (closedPoint R) ≃+* R :=
    (stalkClosedPointIso _).commRingCatIsoToRingEquiv
  have hm (r : R) (v : Fibre M x.hom) : i (b (g (r • v))) = r • i (b (g v)) := by
    unfold g
    erw [fibre_smul r v, germ_smul, b.map_smul, smul_eq_mul, smul_eq_mul, map_mul]
    congr 1
    exact (ConcreteCategory.congr_hom (germ_stalkClosedPointIso_hom (.of R))
      _).trans ((Scheme.ΓSpecIso (.of R)).inv_hom_id_apply r)
  let c : Fibre M x.hom →ₗ[R] R :=
    { toFun := fun v => i (b (g v))
      map_add' := fun _ _ => by erw [map_add, map_add, map_add]
      map_smul' := hm }
  refine ⟨.ofBijective c (i.bijective.comp (b.bijective.comp (fibre_germ_bijective _))),
    fun U s h => ?_⟩
  change i (b (g _)) = _
  unfold g
  erw [value, TopCat.Presheaf.germ_res_apply, raw_coord, hd U s _ (h trivial)]
  rfl

lemma has_basis (h : IsLine M) (x : X.pt R) : Nonempty (Fibre M x.hom ≃ₗ[R] R) := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
  exact ⟨(exists_basis e x).choose⟩

end OAI.NumberTheory.Vojta.FixedRank

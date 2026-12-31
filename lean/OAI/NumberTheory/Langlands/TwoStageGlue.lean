module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
public import OAI.NumberTheory.Langlands.AG.EtaleVClosed
import OAI.NumberTheory.Langlands.AG.PointEq

/-! # Gluing space points in two stages -/

public section

open CategoryTheory IsLocalRing

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X : Space k} {A B : CommAlgCat.{0} k}

/-- Lifting through an étale chart with specified residue. -/
theorem Etale.lift_chart {f : Spec B ⟶ X} (h : Etale f)
    (hA : VClosed A) {K : Type} [Field K] [Algebra k K] (σ : A ⟶ CommAlgCat.of k K)
    (loc : IsLocalHom σ.hom)
    (x : X A) (y : B ⟶ CommAlgCat.of k K) (he : f.app y = X.map σ x) :
    ∃ b : B ⟶ A, f.app b = x ∧ b ≫ σ = y := by
  have := hA.isLocal
  let j := ofPoint x
  let t : (pb f j) (CommAlgCat.of k K) := ⟨⟨y, σ⟩, he⟩
  have ht : Etale (pb.snd f j) :=
    ⟨Relative.pb_snd h.representable j, Relative.pb_snd h.charts j⟩
  have hp : primeMap σ ⊥ = closedPoint A := by
    ext a
    change σ.hom a = 0 ↔ ¬ IsUnit a
    rw [← isUnit_map_iff σ.hom, isUnit_iff_ne_zero, not_not]
  have hh : ptMap (pb.snd f j) (point t ⊥) =
      point (X := Spec A) (𝟙 A) (closedPoint A) := (ptSpec A).injective hp
  obtain ⟨z, hz, he⟩ := ht.lift_vClosed hA _ _ hh
  rw [point_eq_iff_field] at he
  obtain ⟨L, _, _, φ, ψ, _, _, eq⟩ := he
  change z.1.2 = _ at hz
  refine ⟨z.1.1, ?_, ?_⟩
  · rw [z.2, hz]
    exact X.map_id x
  · have h₂ : z.1.2 ≫ φ = σ ≫ ψ := congrArg (pb.snd f j).app eq
    have h₁ : z.1.1 ≫ φ = y ≫ ψ := congrArg (pb.fst f j).app eq
    rw [hz, Category.id_comp] at h₂
    erw [h₂, ← Category.assoc] at h₁
    ext a
    exact ψ.hom.injective (ConcreteCategory.congr_hom h₁ a)

end OAI.NumberTheory.Langlands.AG


namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space CommAlgCat
open scoped Ultra

variable {I : Type} {G : Ground} {F : FieldOver G} {U : UFrame I}

theorem TwoStage.glue (T : TwoStage F U) {X : Space G.k}
    (hex : ∀ p : X.Pt, ∃ (A : _) (x : X A), Etale (ofPoint x) ∧ p ∈ Set.range (point x))
    (x : X (CommAlgCat.of G.k T.W)) (y : X (CommAlgCat.of G.k T.O))
    (he : X.map (ofHom T.spec) x = X.map (ofHom T.frac) y) :
    ∃ z : X (CommAlgCat.of G.k (F.V U)),
      X.map (ofHom T.coarsen) z = x ∧ X.map (ofHom T.reduce) z = y := by
  obtain ⟨A, a, h, p, hp⟩ := hex (point y (closedPoint T.O))
  obtain ⟨ψ, eq, _⟩ := h.lift_vClosed T.o_vClosed y ((ptSpec A).symm p) (by simpa)
  change A ⟶ _ at ψ
  change X.map ψ a = y at eq
  subst y
  rw [← X.map_comp] at he
  obtain ⟨φ, ex, ee⟩ := h.lift_chart T.w_vClosed (ofHom T.spec) T.spec_local x
    (ψ ≫ ofHom T.frac) he.symm
  obtain ⟨f, h₁, h₂⟩ := T.glue_alg φ.hom ψ.hom (ConcreteCategory.congr_hom ee)
  refine ⟨X.map (ofHom f) a, ?_, ?_⟩
  · rw [← X.map_comp]
    exact (congrArg (fun g => X.map (ofHom g) a) h₁).trans ex
  · rw [← X.map_comp]
    exact congrArg (fun g => X.map (ofHom g) a) h₂


end OAI.NumberTheory.Langlands.LatticeModifications.Wall

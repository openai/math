module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeCell
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-! # Narrow a cube to a subobject

In the situation of `Cube.toPair`, `augLift` is (up to isomorphism)
itself just `aug` applied to a different cube. We record the special
case where the pair is formed with a union of closed subschemes.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Cube
open Cell

variable {S : Scheme.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]

lemma narrow (X : Cube ι ⥤ SFT S) {U : SFT S}
    (j : U ⟶ X.obj empty) [Mono j] (h : Factors X j)
    (hc : IsCartesian X)
    (hl : ∀ i, IsClosedImmersion (leg X i).hom)
    (hu : Set.range j.hom ⊆ ⋃ i, Set.range (leg X i).hom) :
    ∃ (Y : Cube ι ⥤ SFT S) (e : punctCell Y ≅ punctCell X)
      (e' : single (Y.obj empty) ≅ single U),
      IsCartesian Y ∧
      (∀ i, IsClosedImmersion (leg Y i).hom) ∧
      (∀ y, ∃ i, y ∈ Set.range (leg Y i).hom) ∧
      e.hom ≫ augLift X j h = aug Y ≫ e'.hom := by
  obtain ⟨Y,τ,r,ht,er⟩ := exists_equifibered X j

  have : Mono (τ.app empty) := er ▸ inferInstanceAs (Mono (r.hom ≫ j))
  have : IsIso (punctCellMap τ) := by
    apply punctCellMap_isIso
    intro a
    obtain ⟨k,ek⟩ := h.all a
    have sq := (ht (stop a.val)).flip
    have := sq.mono_fst_of_mono
    have := split_pull sq (k ≫ r.inv) (by rw [← er]; simpa using ek)
    exact isIso_of_mono_of_isSplitEpi _
  have sq (i) : IsPullback (leg Y i).hom (τ.app _).hom (τ.app empty).hom (leg X i).hom :=
    SFT.isPullback_hom (ht _)
  refine ⟨Y, asIso (punctCellMap τ), asIso (singleMap r.hom),
    IsCartesian.of_equifibered hc ht,
    fun i ↦ MorphismProperty.of_isPullback (sq i).flip (hl i), ?_, ?_⟩
  · intro y
    have : (τ.app empty).hom y ∈ Set.range j.hom := by
      rw [← er]
      exact ⟨r.hom.hom y, rfl⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hu this)
    have : y ∈ Set.range (pullback.fst (τ.app empty).hom (leg X i).hom) :=
      Scheme.Pullback.range_fst .. ▸ hi
    rw [← (sq i).isoPullback_inv_fst] at this
    obtain ⟨z,rfl⟩ := this
    exact ⟨i, _, rfl⟩
  · rw [← cancel_mono (singleMap j)]
    rw [asIso_hom, asIso_hom, Category.assoc, Category.assoc, augLift_mono,
      ← singleMap_comp, er, aug_nat]

end OAI.NumberTheory.Transcendence.Cube

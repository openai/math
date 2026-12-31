module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Read
import OAI.NumberTheory.Langlands.DG.Thick
import OAI.NumberTheory.Langlands.DG.EffTri
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.TriAPI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits

namespace Test

open cpx

universe u

variable {ι : Type} (S : Test ι)

/-- Finite witness uniform in reading target. -/
theorem finite_for_reading_all (X) (x : S.null X) :
    ∃ L : Set S.Packet, L.Finite ∧
      ∀ {D : Type u} [Category.{0} D] [Preadditive D] [Linear ℚ D]
        (R : S.Reading D), R.Basic →
        (∀ a ∈ L, R.dom a) → ∃ h, Acyclic (R.apply X h) := by
  obtain ⟨L,f,w⟩ := thick_has_finiteScope S.rel X x
  refine ⟨L,f,?_⟩
  intro D _ _ _ R b d
  obtain ⟨h,t⟩ := w R.dom d
  exact ⟨h,t _ (thick_acyclic.comap (map R.eval).exact)
    (fun Y y => b _ y (cover_map_inc Y))⟩

/-- Single cone witness for readings of a unit pair. -/
theorem witness_unit [RoofLaw] {X Y : S.Tw.Obj} (f : X ⟶ Y) (h : IsIso (S.q.h.map f)) :
    ∃ Z, S.null Z ∧ (∀ P, Cover Z P ↔ Cover X P ∧ Cover Y P) ∧
      ∀ {D : Type u} [Category.{0} D] [Preadditive D] [Linear ℚ D]
        (R : S.Reading D) (hz : Cover Z R.dom), Acyclic (R.apply Z hz) →
        ∀ k, R.reads X k ↔ R.reads Y k := by

  obtain ⟨f,rfl⟩ := S.Tw.π_surjective f
  let c := tw.coneOf f
  have cover P : Cover c.obj P ↔ Cover X P ∧ Cover Y P := by
    refine ⟨fun hx => ⟨fun i => hx (Sum.inl i), fun i => hx (Sum.inr i)⟩,?_⟩
    rintro ⟨a,b⟩ (i|i)
    · exact a i
    · exact b i
  refine ⟨_, S.null_iff.mpr ((S.q.exact c.tri).iso₁_iff.mp h), cover, ?_⟩
  intro D _ _ _ R hz t k
  obtain ⟨hx,hy⟩ := (cover _).mp hz
  rw [R.reads_iff hx,R.reads_iff hy]
  obtain ⟨_,_,e⟩ := scope_ext hx hy hz ⟨_,_,c.tri⟩
  exact eff_iff_of_acyclic ((map R.eval).exact e).ext t

end Test
end OAI.NumberTheory.Langlands.LatticeModifications

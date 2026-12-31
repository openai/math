module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore
public import OAI.NumberTheory.Langlands.Cube.Total
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Suffix
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.DG.Induct

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


namespace Test
open Cube

variable {ι : Type} (S : Test ι) [RoofLaw]

lemma zero_of_null_cube (X : Vtx 0 ⥤ S.Packet) (h : S.null (tot X)) (v) :
    IsZero (S.gen.obj (X.obj v)) := by
  let a : Unit ≃ Vtx 0 := ⟨fun _ => v, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim ..⟩
  refine (S.null_iff.mp h).of_iso (S.q.h.mapIso
    (cpx.permIso ((cpx.ι _).obj (X.obj v)) (tot X) a ?_ (fun _ => Iso.refl _) ?_))
  · intro
    change (0 : ℤ) = codim v
    simp [codim]
  · intro i j
    change 𝟙 _ ≫ delta X v v = 0 ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact delta_zero X (fun h => by have := h.codim; omega)

omit [RoofLaw] in
private lemma pair (v : Vtx 1) : v = foot 0 false ∨ v = foot 0 true := by
  obtain ⟨⟨b,w⟩,rfl⟩ := (faceEquiv (n := 0) 0).surjective v
  rw [Subsingleton.elim w ⊥]
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma unit_of_null_cube (X : Vtx 1 ⥤ S.Packet) (h : S.null (tot X)) {v w} (f : v ⟶ w) :
    IsIso (S.gen.map (X.map f)) := by
  by_cases he : v = w
  · subst w; rw [uniq f (𝟙 v),X.map_id,S.gen.map_id]; infer_instance

  have hw : w = foot 0 true := (pair w).resolve_left (fun eq =>
    he (le_antisymm (le f) (by rw [eq,Rest.footBot]; exact bot_le)))
  subst w
  obtain rfl := (pair v).resolve_right he
  rw [uniq f ((link 0).app ⊥)]
  obtain ⟨_,t⟩ := S.tri_rest X h
  apply t.iso₁
  apply S.null_iff.mp
  apply S.thick_null.toStable.via_zero
  refine @tw.isZero_of_empty _ _ ?_
  constructor
  intro i
  have ⟨v,e,d⟩ := restEquiv 0 i
  exact (pair v).elim e d

end Test
end OAI.NumberTheory.Langlands.LatticeModifications

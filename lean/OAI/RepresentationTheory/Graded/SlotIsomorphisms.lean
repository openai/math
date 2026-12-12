import OAI.CategoryTheory.GroupoidCoefficients.LabelledWords
import OAI.RepresentationTheory.Graded.CobarProjection

/-!
Bijective maps of slots induce isomorphisms on matrix labels and diagrams of exterior forms.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG Algebraic
open Function (Bijective)

lemma FullyFaithfulOnChains.iso_on {A B : DGCat} {f : A ⟶ B} (h : FullyFaithfulOnChains f) (i j) :
    IsIso (C := CategoryTheory.BigradedDG.Cochain) (f.map i j) :=
  (Chains.iso_iff _).mpr (h i j)

lemma FullyFaithfulOnChains.iso {A B : DGCat} {f : A ⟶ B} (h : FullyFaithfulOnChains f)
    (b : Bijective f.obj) : IsIso f :=
  DGCat.iso_of _ b (by rintro i j _ _ rfl rfl; exact h.iso_on i j)

namespace SlotSystem

open OAI.CategoryTheory.GroupoidCoefficients OAI.Geometry.Skein.EnhancedSewing

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J] {x y : J}
variable {N : Type} [Group N]

theorem matrixLabels_tag_bij (L : SlotSystem J) {f : x ⟶ y}
    (hf : Active f) (b : Bijective (L.targetSlot hf)) (h : PhaseMode) :
    Bijective ((LabelledWord.wordRepresentations h L).tag f) := by
  rw [funext (LabelledWord.tag_active L hf)]
  let e := Equiv.ofBijective _ b
  have l (i : LabelledWord h (L.slotsAt x)) : (i.push e).push e.symm = i := by
    rw [← LabelledWord.push_comp, e.symm_comp_self, LabelledWord.push_id]
  refine ⟨Function.LeftInverse.injective (g := fun (i : LabelledWord h (L.slotsAt y)) => i.push
        e.symm) l,
    fun i => ⟨i.push e.symm, ?_⟩⟩
  change (i.push e.symm).push e = i
  rw [← LabelledWord.push_comp, e.self_comp_symm, LabelledWord.push_id]

theorem transition_forms_bij (L : SlotSystem J) (R : DilationGroup N) (T : DilationCharacter J)
    {f : x ⟶ y} (hf : Active f) (b : Bijective (L.targetSlot hf)) (nz : T.val f ≠ 0)
    (p : Prop) : Bijective ((L.transition R T f).forms p) := by
  let e := Equiv.ofBijective _ b
  let z : R.DilationMap R (R.dilate (T.val f)⁻¹) :=
    ⟨R.dilate_reg _, fun _ _ => by rw [← R.dilate_mul, ← R.dilate_mul, mul_comm]⟩
  let g : DilationHom (L.dilationGroup R x) (L.dilationGroup R y) :=
    ⟨_, DilationGroup.DilationMap.pi fun j =>
      z.comp (vertexDilationHom R (some (e.symm j))).arrow⟩
  have left : (L.transition R T f).comp g = .id _ := by
    refine DilationHom.ext fun n => funext fun i => ?_
    change (L.transition R T f).groupHom (g.groupHom n) i = n i
    rw [L.transition_some R T (L.loc_active hf i)]
    change R.dilate _ (R.dilate _ (n (e.symm (e i)))) = _
    rw [e.symm_apply_apply, ← R.dilate_mul, mul_inv_cancel₀ nz, R.dilate_one]
  have right : g.comp (L.transition R T f) = .id _ := by
    refine DilationHom.ext fun n => funext fun j => ?_
    change R.dilate _ ((L.transition R T f).groupHom n (e.symm j)) = n j
    rw [L.transition_some R T (L.loc_active hf _), ← R.dilate_mul, inv_mul_cancel₀ nz, R.dilate_one]
    exact congrArg n (e.apply_symm_apply j)
  constructor
  · apply Function.LeftInverse.injective (g := g.forms p)
    intro v
    rw [← DilationHom.forms_comp, left, DilationHom.forms_id]
  · intro v
    exact ⟨g.forms p v, by rw [← DilationHom.forms_comp, right, DilationHom.forms_id]⟩

variable (L : SlotSystem J) {R : DilationGroup N} {h : PhaseMode}
  (K : ReductiveAction R (wordCoordinates h))
  (T : DilationCharacter J) {f : x ⟶ y}

lemma exteriorDiagram_map_iso (hf : Active f)
    (b : Bijective (L.targetSlot hf)) (nz : T.val f ≠ 0) :
    IsIso ((L.exteriorDiagram K T (LabelledWord.wordRepresentations h L)).map hf) :=
  ((L.formsCommutativeCoefficientsAction K T).tensorCoefficients.map_full
      (LabelledWord.wordRepresentations h L) hf b.1
    (L.transition_forms_bij R T hf b nz True)).iso (L.matrixLabels_tag_bij hf b h)

end SlotSystem

end

end OAI.RepresentationTheory.Graded

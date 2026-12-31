module

public import OAI.NumberTheory.Langlands.AG.LinePic
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.SerreAPI
public import OAI.NumberTheory.Langlands.AG.HigherAPI
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.QC.Vanish
import OAI.NumberTheory.Langlands.AG.LES.DimensionShift
import OAI.NumberTheory.Langlands.AG.QC.FiniteSES
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.PushMapAt
import OAI.NumberTheory.Langlands.AG.QC.TensorExact
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.FTSepTools

/-! # Section surjectivity by Serre vanishing

Here 'ordinary' refers to schemes before perfecting. -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Amplify

open AG Space QC Filter

variable {k : Type} [Field k] {X Y Z : Space k}

@[expose] public def Extends (f : Y ⟶ X) (L : Line X) : Prop :=
  Function.Surjective (Sec.pull f (M := L.sheaf))

variable {L M : Line X} {f : Y ⟶ X} {g : Z ⟶ Y}

public lemma Extends.cls (h : Extends f L) (e : L.cls = M.cls) : Extends f M := by
  obtain ⟨i⟩ := (Line.cls_eq_iff _ _).mp e
  exact Sec.surj_of_iso i.symm h

public lemma Extends.id (L : Line X) : Extends (𝟙 X) L := fun _ => ⟨_, rfl⟩

public lemma Extends.comp (h : Extends f L) (h' : Extends g (L.pull f)) :
    Extends (g ≫ f) L := Function.Surjective.comp h' h

public lemma Extends.of_comp (h : Extends (g ≫ f) L) : Extends g (L.pull f) := by
  intro t
  obtain ⟨s, rfl⟩ := h t
  exact ⟨s.pull f, rfl⟩

public lemma Extends.iso (f : Y ⟶ X) [IsIso f] (L : Line X) : Extends f L := by
  have h : Extends (f ≫ inv f) (L.pull f) := by rw [IsIso.hom_inv_id]; exact .id _
  exact h.of_comp.cls (by rw [← Pic.pull_cls, ← Pic.pull_cls, ← Pic.pull_comp,
    IsIso.inv_hom_id, Pic.pull_id])

open CategoryTheory.Limits

-- As QC.unit_tensor in ../../AG/ProjTwists.
lemma unit_tensor (f : Y ⟶ X) [HasPush f] (A B : QC X) :
    (pullPushAdj f).unit.app (A.tensor B) =
      (tensorRight B).map ((pullPushAdj f).unit.app A) ≫
      projectionMap f ((pull f).obj A) B := by
  change _ = tensorHom _ (𝟙 B) ≫ _
  apply push_ext
  erw [Functor.map_comp, Category.assoc, projectionMap_counit, pull_tensorHom]
  erw [pushCounit, (pullPushAdj f).left_triangle_components,
    ← tensorHom_comp, pushCounit, (pullPushAdj f).left_triangle_components,
    (pull f).map_id, Category.id_comp, tensorHom_id]
  rfl

lemma surj_comp {A B C : QC X} {a : A ⟶ B} {b : B ⟶ C}
    (ha : Function.Surjective (Sec.map a)) (hb : IsIso b) :
    Function.Surjective (Sec.map (a ≫ b)) := by
  intro t
  obtain ⟨s, e⟩ := ha (t.map (inv b))
  exact ⟨s, by rw [Sec.map_comp, e, ← Sec.map_comp, IsIso.inv_hom_id, Sec.map_id]⟩

variable [HigherAPI] [FTSep X]

-- As BigCriterion.sec_surj in ../../AG/BigCriterion/Big.
lemma sec_surj {K A B : QC X} {a : K ⟶ A} {b : A ⟶ B}
    (h : SEPair a b) (hk : K.Acyclic) : Function.Surjective (Sec.map b) := by
  have e := ((HigherAPI.les_coh X).sePair_zero h (hk 0)).epi_g
  rw [coh_zero, ModuleCat.epi_iff_surjective] at e
  intro t
  obtain ⟨x, rfl⟩ := (secsEquiv B).surjective t
  obtain ⟨y, rfl⟩ := e x
  exact ⟨_, (secsEquiv_naturality ..).symm⟩

/-- Apply Serre vanishing on the kernel of the adjunction unit
`O_X → f_* O_Y`; tensoring the short exact sequence by a high
power gives surjectivity on sections. Identify by projection formula. -/
public lemma serre [AmpleAPI] [SerreAPI] (hp : Proper (toPt X)) (hf : ClosedImm f)
    (ha : Ample L) : ∀ᶠ n in atTop, Extends f (L.pow n) := by
  have := hf.ftSep
  let b : unit X ⟶ _ := (pullPushAdj f).unit.app (unit X)
  have : Epi b := (QC.epi_iff _).mpr (surjective_pushUnit hf _)
  have hk : (kernel b).IsFinite :=
    (show (unit X).IsFinite from (Line.one X).isLine.isBundle.isFinite).subobject
      (noethCharts_of_finiteType hp.finiteType.locallyFiniteType) (kernel.ι b)
  filter_upwards [SerreAPI.vanishing hp hk (ha.relAmple (QcSepScheme.sep _))] with n hv
  let B := (L.pow n).sheaf
  have hs : Function.Surjective (Sec.map ((tensorRight B).map b)) := by
    have := (L.pow n).isLine.isBundle.isFlat.tensorRight_leftExact
    exact sec_surj ((SEPair.kernel b).map _) ((HigherAPI.acyclic_iff _).mpr hv)
  have h : Function.Surjective (Sec.map ((pullPushAdj f).unit.app ((unit X).tensor B))) := by
    rw [unit_tensor]
    exact surj_comp hs (hf.affine.isIso_projectionMap _ _)
  apply Sec.surj_of_iso (tensorLid B).symm
  intro t
  obtain ⟨u, rfl⟩ := (pushSecEquiv f _).surjective t
  obtain ⟨s, rfl⟩ := h u
  exact ⟨s, (pushSecEquiv_unit ..).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Amplify

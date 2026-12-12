module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.ChainImage
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Prism
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Cofiltered categories have acyclic nerve

Any homology class on the nerve lifts through an under-category: use
a cone on the finite diagram supporting a representative chain.
-/

public section
noncomputable section

open CategoryTheory Simplicial Opposite
universe u

namespace OAI.NumberTheory.Transcendence.SC
open Cx

variable {A : Type*} [AddCommGroup A]
  {C : Type u} [SmallCategory C] [IsCofiltered C]

lemma subcone {n : ℕ} (s : Finset (nerve C _⦋n⦌)) :
    ∃ (k : C) (J : Type u) (_ : SmallCategory J) (F : J ⥤ Under k),
      let f := nerveMap (F ⋙ Under.forget k)
      (∀ a, Function.Injective (f.app a)) ∧ (∀ x ∈ s, x ∈ Set.range (f.app (op ⦋n⦌))) := by
  classical
  let O := s.biUnion (fun x => Finset.univ.image x.obj)
  have mem (x : s) (i) : x.val.obj i ∈ O :=
    Finset.mem_biUnion.mpr ⟨x,x.prop, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

  let pack (t : Σ (_ : s) (i j : Fin ((op ⦋n⦌).unop.len+1)), i ⟶ j) :
      Σ' (X Y : C) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y :=
    ⟨_, _, mem t.1 _, mem t.1 _, t.1.val.map t.2.2.2⟩
  obtain ⟨k, leg, hleg⟩ := IsCofiltered.inf_exists O (Finset.univ.image pack)
  let node (X : O) : Under k := Under.mk (leg X.prop)
  refine ⟨k, _, _, inducedFunctor node, injective_nerveMap _ (Subtype.val_injective), ?_⟩
  intro x hx
  let y : nerve (InducedCategory _ node) _⦋n⦌ := {
    obj i := ⟨_, mem ⟨x,hx⟩ i⟩
    map f := InducedCategory.homMk (Under.homMk (x.map f) (hleg _ _
      (Finset.mem_image_of_mem pack (Finset.mem_univ ⟨⟨x,hx⟩, _, _, f⟩))))
    map_id i := by ext; exact x.map_id i
    map_comp f g := by ext; exact x.map_comp f g }
  exact ⟨y,rfl⟩

lemma lift_under {i} (x : (chain A (nerve C)).H i) :
    ∃ k, x ∈ Set.range ((chainMap A (nerveMap (Under.forget k))).H i) := by
  obtain ⟨z,hz,rfl⟩ := cl_surj x
  rcases neg_nat_or_pos i with ⟨n,h⟩|hi
  · obtain ⟨k,J,_,F,hinj,hs⟩ := subcone (coefficients h z).support
    let f := nerveMap F ≫ nerveMap (Under.forget k)
    obtain ⟨w,e⟩ := (range_chainMap f h z).mpr hs
    subst z
    have hw : (chain A (nerve J)).Cycle w := by
      apply injective_chainMap A f (fun _ => hinj _) (i+1)
      rw [← Hom.comm, hz.d_zero, map_zero]
    refine ⟨k, (chainMap A (nerveMap F)).H i ((chain A (nerve J)).cl w), ?_⟩
    rw [← Hom.H_cl _ hw]
    rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, ← chainMap_comp]
  · obtain ⟨k⟩ := (IsCofiltered.nonempty : Nonempty C)
    refine ⟨k,0,?_⟩
    rw [(chain_isLE _ _ _ hi).allEq z 0]
    simp

variable (A C)

theorem aug_qiso_of_cofiltered : (aug A (nerve C)).Qiso := by
  intro i
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨k,y,rfl⟩ := lift_under x
    rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, aug_map] at hx
    have : y = 0 :=
      ((initialContract A Under.mkIdInitial).aug_qiso i).1 (hx.trans (map_zero _).symm)
    rw [this, map_zero]
  · intro x
    obtain ⟨k⟩ := (IsCofiltered.nonempty : Nonempty C)
    let v : nerve C _⦋0⦌ := ComposableArrows.mk₀ k
    exact ⟨(atVertex A v).H i x, by
      rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, aug_atVertex, Hom.id_H]; rfl⟩

end OAI.NumberTheory.Transcendence.SC

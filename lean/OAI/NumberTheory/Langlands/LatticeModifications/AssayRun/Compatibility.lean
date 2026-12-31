module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.Spec
public import OAI.CategoryTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Lattice

/-!
# Ordinary cuts: exact subword compatibility

Register condition (before padding).
Survives a wire specialization; thus notably one can use actual
representatives through specialization, with exact compatibility.
Also the window reading at an outpost: still exact containment
in the image of the tensor of the cuts for the subwords.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open CategoryTheory.Langlands

open Supply
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {Y Y' : WireSys B.N}

structure Coherent (p : ∀ w, B.Cuts S Y w) (L : Sigils) : Prop where
  empty : p ∅ = ⊤
  span {u w : Sigils} (hu : u ⊆ w) (hw : w ⊆ L) : p w ≤ (B.lib S).spanCut Y w (p u)

variable {p : ∀ w, B.Cuts S Y w} {L u v w : Sigils}

theorem coherent (p : (B.script S Y).Plan) (h : p.On L) :
    Coherent (B := B) (S := S) (Y := Y) p L := by
  have k := (Ordinary.role_iff _ _).mp h
  exact ⟨k.empty, k.span Place.strong⟩

theorem Coherent.rect (h : Coherent p L)
    (e : CatWords u v w) (hw : w ⊆ L) :
    p w ≤ Y.map ((B.lib S).mul u v w) (Y.ten.rect (p u) (p v)) := by
  erw [← Book.spanCut_inf_eq Y Place.strong e]
  exact le_inf (h.span e.left hw) (h.span e.right hw)

theorem Coherent.sp (h : Coherent p L) (f : Y.Spec Y') :
    Coherent (B := B) (S := S) (Y := Y') (fun w => f.sp (p w)) L where
  empty := h.empty ▸ f.sp_top
  span := by
    intro u w hu hw
    have e : CatWords u (w \ u) w := ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hu⟩
    refine (f.mono (h.span hu hw)).trans ?_
    apply le_of_eq
    let i := ((Place.strong (B := B) (S := S) w).mul_iso e Finset.Subset.rfl).iso
    exact (f.sp_map_iso i _).trans (congrArg (Y'.map i.hom) (f.sp_cyl _ (p u)))

variable [GenericKit.{0}] (o : Outpost B)

/-- Bundle-level product map. -/
abbrev assemble (S : FieldSetup F) (u v w : Sigils) :
    Mor (o.bundle S u ⊗ₒ o.bundle S v) (o.bundle S w) :=
  (o.cast.mul _ _).hom ≫ₐ o.cast.map ((B.lib S).mul u v w)

lemma assemble_iso (S : FieldSetup F) (e : CatWords u v w) :
    (assemble o S u v w).IsIso :=
  (o.cast.mul _ _).hom_isIso.seq (o.cast.map_isIso ((Place.strong _).mul_iso e Finset.Subset.rfl))

variable {o}

theorem Coherent.generic {p : ∀ w, o.Cuts S w}
    (h : Coherent (B := B) (S := S) (Y := o.sys) p L) (e : CatWords u v w) (hw : w ⊆ L) :
    p w ≤ ((gen o.C).map (assemble o S u v w)).push ((p u).tensor (p v)) := by
  refine (h.rect e hw).trans (le_of_eq ?_)
  refine (congrArg (o.sys.map ((B.lib S).mul u v w)) (o.fiber.wireSys_rect (p u) (p v))).trans ?_
  rw [assemble, AF.map_seq, Mor.seq_push, ← Mor.aid_seq ((gen _).map (o.cast.mul _ _).hom)]
  rfl

theorem Coherent.window {p : ∀ w, o.Cuts S w}
    (h : Coherent (B := B) (S := S) (Y := o.sys) p L) (e : CatWords u v w) (hw : w ⊆ L)
    (d : ℝ) :
    genRed d (p w) ≤ ((win d).map (assemble o S u v w)).push
      ((genRed d (p u)).tensor (genRed d (p v))) := by
  rw [← genRed_tensor, ← genRed_push (assemble_iso o S e).strictMono]
  exact genRed_mono _ (h.generic e hw)

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

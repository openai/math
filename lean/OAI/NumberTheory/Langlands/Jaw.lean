module

public import OAI.NumberTheory.Langlands.DG.Skeleton
public import OAI.NumberTheory.Langlands.StableFF
import OAI.NumberTheory.Langlands.DG.DiagZero
import OAI.NumberTheory.Langlands.TriCat.StableImage
import Mathlib.Data.Finset.Max

/-!
# Peeling generators

Finite ordered testing families on linear skeletons and their full
subcategories. Recognition of boxes of free diagrams; also cofree.
-/

@[expose] public section

noncomputable section


open CategoryTheory Limits
open scoped ZeroObject

namespace OAI.NumberTheory.Langlands

namespace TriCat

variable {C D : TriCat} {I : Type} [PartialOrder I] [Finite I]
    (v : I → C ⥤ D) (ex : ∀ i, Exact (v i))
    (detect : ∀ X, (∀ i, IsZero ((v i).obj X)) → IsZero X)
    {P : C → Prop}

include ex detect


theorem peel (h : C.Stable P)
    (piece : ∀ X i, ∃ Y, ∃ f : Y ⟶ X, P Y ∧ IsIso ((v i).map f) ∧
      ∀ j, ¬ i ≤ j → IsZero ((v j).obj Y)) (X) : P X := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ (s : Finset I), (∀ i ∈ s, ∀ j, i ≤ j → j ∈ s) →
      ∀ X, (∀ i ∉ s, IsZero ((v i).obj X)) → P X from
    this .univ (by simp) X (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro upper X zero
    obtain rfl | ne := Finset.eq_empty_or_nonempty s
    · exact h.via_zero (detect X (fun i => zero i (by simp)))
    obtain ⟨i,hi,minimal⟩ := Finset.exists_minimal ne
    obtain ⟨Y,f,hY,hf,z⟩ := piece X i
    obtain ⟨Z,_,t⟩ := C.cone f
    refine h.mid t.ext hY (ih (s.erase i) (Finset.erase_ssubset hi) ?_ Z ?_)
    · intro j hj' k jk
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj'
      refine Finset.mem_erase.mpr ⟨?_,upper j hj k jk⟩
      rintro rfl
      exact hne (jk.antisymm (minimal hj jk))
    · intro j hj
      apply (ex j t).iso₁_iff.mp
      obtain rfl|jne := eq_or_ne j i
      · exact hf
      have hj' : j ∉ s := fun e => hj (Finset.mem_erase.mpr ⟨jne,e⟩)
      exact (z j (fun ij => hj' (upper i hi j ij))).isIso (zero j hj') _


theorem peel_right (h : C.Stable P)
    (piece : ∀ X i, ∃ Y, ∃ f : X ⟶ Y, P Y ∧ IsIso ((v i).map f) ∧
      ∀ j, ¬ j ≤ i → IsZero ((v j).obj Y)) (X) : P X := by
  refine peel (C := C.op) (D := D.op) (fun i : Iᵒᵈ => (v i).op)
    (fun i => (ex i).op) (fun X z => (detect _ (fun i => (z i).unop)).op)
    h.op ?_ (.op X)
  intro X i
  obtain ⟨Y,f,hY,hf,z⟩ := piece X.unop i
  exact ⟨.op Y,f.op,hY,show IsIso ((v i).map f).op from inferInstance,
    fun j ji => (z j ji).op⟩

end TriCat

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {F : C ⥤ D} {G : D ⥤ E} {X Y : C}

lemma BijHom.of_comp_left (h : BijHom F X Y) :
    BijHom (F ⋙ G) X Y ↔ BijHom G (F.obj X) (F.obj Y) :=
  Function.Bijective.of_comp_iff G.map h

lemma BijHom.of_comp_right (k : BijHom G (F.obj X) (F.obj Y)) :
    BijHom (F ⋙ G) X Y ↔ BijHom F X Y :=
  Function.Bijective.of_comp_iff' k _

lemma BijHom.comp (h : BijHom F X Y) (k : BijHom G (F.obj X) (F.obj Y)) :
    BijHom (F ⋙ G) X Y := h.of_comp_left.mpr k

end

namespace DG.lin

set_option backward.isDefEq.lazyProjDelta false

universe u

variable {A B : Type}
  [Category.{0} A] [Preadditive A] [Linear ℚ A]
  [Category.{0} B] [Preadditive B] [Linear ℚ B]
  {T : DGCat.{u}} {C : DGCat}
  {I : Type} [PartialOrder I]
  (K : Strict C (lin A ⇉ T)) (idx : I → A)

/-- Finite (under the finiteness assumption on I) ordered family of
test points in A. -/
structure Ordered : Prop where
  proper : Proper A
  one (i : I) : Function.Bijective (fun q : ℚ => q • 𝟙 (idx i))
  zero (i j : I) : ¬ i ≤ j → Subsingleton (idx i ⟶ idx j)

structure Frame : Prop extends Ordered idx where
  ff (X Y : C.Obj) : BijHom K.h X Y
  detects (X : C.Obj) : (∀ i, IsZero ((K.obj X).ob (idx i))) → IsZero X


variable {K idx}

lemma Ordered.frameId (o : Ordered idx) (all : Function.Surjective idx) :
    Frame (Strict.id (lin A ⇉ T)) idx where
  toOrdered := o
  ff _ _ := by rw [Strict.id_h]; exact Function.bijective_id
  detects X h := Diag.isZero_of_ob (by
    intro a
    obtain ⟨i, rfl⟩ := all a
    exact h i)

variable (K idx)

structure LeftFrame : Prop extends Frame K idx where
  free (i : I) (Z : T.Obj) : ∃ X η, Free (K.obj X) (idx i) Z η

structure RightFrame : Prop extends Frame K idx where
  cofree (i : I) (Z : T.Obj) : ∃ X ε, Cofree (K.obj X) (idx i) Z ε

variable [VertexLaw.{u}] [Finite I] [Stable T] [Stable C] {K idx} {P : C.Obj → Prop}

lemma Frame.peel_free (s : Frame K idx)
    (p : C.triCat.Stable P)
    (exists_free : ∀ i Z, ∃ Y η, P Y ∧ Free (K.obj Y) (idx i) Z η) :
    ∀ X, P X := by
  refine TriCat.peel (C := C.triCat) (D := T.triCat)
    (fun i => K.h ⋙ (vert T (K := (lin A).bar) (idx i)).h)
    (fun i => K.exact.comp (vert T _).exact) s.detects p ?_
  intro X i
  obtain ⟨Y,η,y,free⟩ := exists_free i ((K.obj X).ob (idx i))
  obtain ⟨g,hg⟩ := (VertexLaw.bijective s.proper free (K.obj X)).2 (𝟙 _)
  obtain ⟨f,rfl⟩ := (s.ff Y X).2 g
  have := free.isIso_of (s.one i)
  exact ⟨Y,f,y,isIso_of_hom_comp_eq_id η hg,fun j h => free.zero (s.zero i j h)⟩

lemma Frame.peel_cofree (s : Frame K idx)
    (p : C.triCat.Stable P)
    (exists_cofree : ∀ i Z, ∃ Y ε, P Y ∧ Cofree (K.obj Y) (idx i) Z ε) :
    ∀ X, P X := by
  refine TriCat.peel_right (C := C.triCat) (D := T.triCat)
    (fun i => K.h ⋙ (vert T (K := (lin A).bar) (idx i)).h)
    (fun i => K.exact.comp (vert T _).exact) s.detects p ?_
  intro X i
  obtain ⟨Y,ε,y,cofree⟩ := exists_cofree i ((K.obj X).ob (idx i))
  obtain ⟨g,hg⟩ := (VertexLaw.bijective_cofree s.proper cofree (K.obj X)).2 (𝟙 _)
  obtain ⟨f,rfl⟩ := (s.ff X Y).2 g
  have := cofree.isIso_of (s.one i)
  exact ⟨Y,f,y,isIso_of_comp_hom_eq_id ε hg,fun j h => cofree.zero (s.zero j i h)⟩

/-- The free objects span K. -/
def FreeSpan (K : Strict C (lin A ⇉ T)) (idx : I → A) : Prop :=
  ∀ P, C.triCat.Stable P →
    (∀ (i : I) {X Z η}, Free (K.obj X) (idx i) Z η → P X) →
    ∀ X, P X

lemma LeftFrame.spans (s : LeftFrame K idx) : FreeSpan K idx := by
  intro P p h
  refine s.toFrame.peel_free p ?_
  intro i Z
  obtain ⟨X,η,z⟩ := s.free i Z
  exact ⟨X,η,h i z,z⟩


/-- The cofree objects span K. -/
def CofreeSpan (K : Strict C (lin A ⇉ T)) (idx : I → A) : Prop :=
  ∀ P, C.triCat.Stable P →
    (∀ (i : I) {X Z ε}, Cofree (K.obj X) (idx i) Z ε → P X) →
    ∀ X, P X

lemma RightFrame.spans (s : RightFrame K idx) : CofreeSpan K idx := by
  intro P p h
  refine s.toFrame.peel_cofree p ?_
  intro i Z
  obtain ⟨X,ε,z⟩ := s.cofree i Z
  exact ⟨X,ε,h i z,z⟩

variable (R : B ⥤ A) [R.Additive] {j : I → B}

omit [VertexLaw.{u}] [Finite I] [PartialOrder I] [Stable T] in
lemma FreeSpan.restrict (s : FreeSpan K (R.obj ∘ j))
    (bij : ∀ b b', Function.Bijective (R.map (X := b) (Y := b'))) :
    FreeSpan ((lin.restrict R T).comp K) j := by
  intro P p h
  exact s _ p fun i _ _ _ f => h i (f.restrict (fun b => bij ..))

omit [Finite I] [PartialOrder I] in
lemma FreeSpan.bij (s : FreeSpan K (R.obj ∘ j)) (a : Proper A) (b : Proper B)
    (bij : ∀ c c', Function.Bijective (R.map (X := c) (Y := c'))) (X : C.Obj) :
    ∀ Y, BijHom (lin.restrict R T).h (K.obj X) Y :=
  s _ ((lin.restrict R T).stable_bij_l.comap K.exact)
    (fun _ _ _ _ f => f.res_bijective b a (fun _ => bij ..)) X


omit [VertexLaw.{u}] [Finite I] [PartialOrder I] [Stable T] in
lemma CofreeSpan.restrict (s : CofreeSpan K (R.obj ∘ j))
    (bij : ∀ b b', Function.Bijective (R.map (X := b) (Y := b'))) :
    CofreeSpan ((lin.restrict R T).comp K) j := by
  intro P p h
  exact s _ p fun i _ _ _ f => h i (f.restrict (fun b => bij ..))

omit [Finite I] [PartialOrder I] in
lemma CofreeSpan.bij (s : CofreeSpan K (R.obj ∘ j)) (a : Proper A) (b : Proper B)
    (bij : ∀ c c', Function.Bijective (R.map (X := c) (Y := c'))) (X : C.Obj) :
    ∀ Y, BijHom (lin.restrict R T).h Y (K.obj X) :=
  s _ ((lin.restrict R T).stable_bij_r.comap K.exact)
    (fun _ _ _ _ f => f.res_bijective b a (fun _ => bij ..)) X


lemma LeftFrame.equivalence (s : LeftFrame K (R.obj ∘ j)) (b : Ordered j)
    (all : Function.Surjective j)
    (bij : ∀ c c', Function.Bijective (R.map (X := c) (Y := c'))) :
    ((restrict R T).comp K).h.IsEquivalence := by
  let L := (restrict R T).comp K
  have ff (X Y) : BijHom L.h X Y := by
    unfold L
    rw [Strict.comp_h]
    exact (s.ff X Y).comp
      (s.spans.bij R s.proper b.proper bij X _)
  have : L.h.Full := ⟨(ff ..).2⟩
  refine ⟨⟨fun h => (ff ..).1 h⟩, inferInstanceAs L.h.Full,
    ⟨(b.frameId all).peel_free L.exact.stable_essImage ?_⟩⟩
  intro i Z
  obtain ⟨X,η,f⟩ := s.free i Z
  exact ⟨L.obj X,η,⟨X,⟨.refl _⟩⟩,f.restrict (fun _ => bij ..)⟩


lemma RightFrame.equivalence (s : RightFrame K (R.obj ∘ j)) (b : Ordered j)
    (all : Function.Surjective j)
    (bij : ∀ c c', Function.Bijective (R.map (X := c) (Y := c'))) :
    ((restrict R T).comp K).h.IsEquivalence := by
  let L := (restrict R T).comp K
  have ff (X Y) : BijHom L.h X Y := by
    unfold L
    rw [Strict.comp_h]
    exact (s.ff X Y).comp
      (s.spans.bij R s.proper b.proper bij Y _)
  have : L.h.Full := ⟨(ff ..).2⟩
  refine ⟨⟨fun h => (ff ..).1 h⟩, inferInstanceAs L.h.Full,
    ⟨(b.frameId all).peel_cofree L.exact.stable_essImage ?_⟩⟩
  intro i Z
  obtain ⟨X,ε,f⟩ := s.cofree i Z
  exact ⟨L.obj X,ε,⟨X,⟨.refl _⟩⟩,f.restrict (fun _ => bij ..)⟩

end DG.lin
end OAI.NumberTheory.Langlands

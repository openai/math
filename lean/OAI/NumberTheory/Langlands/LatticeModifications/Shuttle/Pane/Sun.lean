module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pane.Corona

/-!
# Sun law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pane

open _root_.CategoryTheory DG


open Probe SubLine Function

private lemma pre {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) {X Y Z} (b : X ⟶ Y)
    (x : Bijective (F.map (X := X) (Y := Z))) (y : Bijective (F.map (X := Y) (Y := Z)))
    (i : IsIso (F.map b)) :
    Bijective (fun f : Y ⟶ Z => b ≫ f) := by
  constructor
  · intro f g e
    apply y.1
    rw [← cancel_epi (F.map b), ← F.map_comp, ← F.map_comp]
    exact congrArg F.map e
  · intro f
    obtain ⟨g,m⟩ := y.2 (inv (F.map b) ≫ F.map f)
    exact ⟨g,x.1 (by rw [F.map_comp,m,IsIso.hom_inv_id_assoc])⟩

variable {ι : Type} {s t : Set (ι → ℚ)} {d : ι → ℕ}
variable {A B : DGCat.{0}}

lemma Sunny.trim (h : s ⊆ t) {X Y : (SubLine.cat d t B).Obj}
    {b : X ⟶ Y} {u} (m : Sunny u b) :
    Sunny u ((SubLine.trim d h B).h.map b) := by
  obtain ⟨y,k,p⟩ := m
  refine ⟨y,k,fun a l => ?_⟩
  change IsIso (atV (((widenMap d h).pull B).h.map b) a)
  erw [atV_pull]
  exact p ((widenMap d h).obj a) l

variable [Stable B] [Finite ι]

-- Speed defeq through nested categories.
set_option backward.isDefEq.lazyProjDelta false in
lemma Sunny.pre [TipAPI.{0}] {l u : ι → ℚ} (a : ∀ i, l i < u i)
    {X Y Z : (SubLine.cat d (Set.Icc l u) B).Obj}
    {b : X ⟶ Y} (m : Sunny u b) (z : Global Z) :
    Bijective (fun f : Y ⟶ Z => b ≫ f) := by
  obtain ⟨y,k,p⟩ := m
  have h := Set.Icc_subset_Icc (le_sup_left (a := l) (b := y)) (le_refl u)
  have top : Summit (Set.Icc (l ⊔ y) u) (Set.Icc l u) :=
    ⟨_,_,fun i => max_lt (a i) (k i), le_rfl, Set.Icc_subset_Iic_self⟩
  refine Pane.pre (SubLine.trim d h B).h b (top.bijective h X z)
    (top.bijective h Y z) (isIso_of_atV _ fun i => ?_)
  unfold SubLine.trim
  rw [atV_pull]
  exact p ((widenMap d h).obj i) (le_sup_right.trans i.2.1)

variable [Stable A] [RangeLaw.{0}] [PatchAPI.{0}]
variable (J : Enh A B) [J.h.Full] [J.h.Faithful]

lemma view_bij (p : Patch s) (X Y : (Probe.cat ℚ d A).Obj) :
    Bijective ((view d s J).map (X := X) (Y := Y)) :=
  (PatchAPI.bijective p _ _).comp (Stem.Bay.post_pair J X Y)

def viewFF (p : Patch s) : (view d s J).FullyFaithful := by
  have : (view d s J).Full := ⟨fun {_ _} => (view_bij J p _ _).2⟩
  have : (view d s J).Faithful := ⟨fun h => (view_bij J p _ _).1 h⟩
  exact .ofFullyFaithful _

lemma sunLaw [TipAPI.{0}] : SunLaw d s J := by
  intro l u a h K Z X b m
  have v : Bijective (((view d s J) ⋙ (trim d h B).h).map (X := K) (Y := Z)) := by
    rw [view_trim]
    exact view_bij J (.of_Icc _ _ a) _ _
  exact ((m.trim h).pre a ((global_view s J Z).trim h)).comp v

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pane

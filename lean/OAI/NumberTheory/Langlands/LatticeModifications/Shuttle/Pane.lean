module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.FilmView
public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch

/-!
# The restriction of a global probe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Probe DGCat

namespace Pane

variable {ι : Type} {A B : DGCat.{0}}
variable {s t : Set (ι → ℚ)}

abbrev view (d : ι → ℕ) (s) (J : Enh A B) :=
  (J.post (Probe.shape ℚ d)).h ⋙ (SubLine.restrict d s B).h

lemma view_trim (d : ι → ℕ) (h : s ⊆ t) (J : Enh A B) :
    view d t J ⋙ (SubLine.trim d h B).h = view d s J := by
  unfold view
  rw [Functor.assoc, ← Strict.comp_h, SubLine.trim_restrict]

lemma view_post (d : ι → ℕ) (s) (J : Enh A B) :
    view d s J = (SubLine.restrict d s A).h ⋙ (J.post (SubLine.shape d s)).h :=
  postPull ..

lemma view_vert {d : ι → ℕ} (J : Enh A B) (x : SubLine d s) :
    view d s J ⋙ (vert B x).h = Probe.eval ℚ d A x.level ⋙ J.h := by
  erw [view_post, Functor.assoc, postVert, ← Functor.assoc, pullVert]
  rfl

variable {d : ι → ℕ}

/-- Invertible in the upper tail, starting strictly before x. -/
def Sunny (x : ι → ℚ) {X Y : (SubLine.cat d s A).Obj} (f : X ⟶ Y) : Prop :=
  ∃ y, (∀ i, y i < x i) ∧ ∀ t : SubLine d s, y ≤ t.level → IsIso ((vert A t).h.map f)

lemma Sunny.iso {x : ι → ℚ} {X Y : (SubLine.cat d s A).Obj} {f : X ⟶ Y} (h : Sunny x f)
    (t : SubLine d s) (g : x ≤ t.level) : IsIso ((vert A t).h.map f) :=
  let ⟨_,l,k⟩ := h
  k t ((show _ ≤ x from fun i => (l i).le).trans g)

/-- Full faithfulness across a prefix, precomposing from the model. -/
def SunLaw (d : ι → ℕ) (s : Set (ι → ℚ)) (J : Enh A B) : Prop :=
  ∀ l u : ι → ℚ, (∀ i, l i < u i) → ∀ sub : Set.Icc l u ⊆ s,
    ∀ (K Z : (Probe.cat ℚ d A).Obj) (X : (SubLine.cat d s B).Obj)
      (β : X ⟶ (view d s J).obj K), Sunny u β →
    Function.Bijective (fun f : K ⟶ Z =>
      (SubLine.trim d sub B).h.map β ≫ (SubLine.trim d sub B).h.map ((view d s J).map f))

end Pane

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

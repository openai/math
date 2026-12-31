module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Panel
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Reorder
import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Tracks

/-!
# Lifting traces to screens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama

open FundamentalCurve.Shadow
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {V : Type}
  {S T : Scope C} {ι Ω : Type} (P : Panorama S T ι Ω)
  {k : Type} [CommRing k] {b : Pool V} {L : V → C}
  (F : S.Panel k b L) (G : T.Panel k b L)

def ProjectsAt (w : b.Word) (x : F.model.R) (y : Ω → G.model.R) : Prop :=
  ∃ f g, P.Tracks f g ∧ F.put w f = x ∧ (fun t => G.put w (g t)) = y

def Projects (x : F.model.R) (y : Ω → G.model.R) : Prop :=
  ∃ w : b.Word, P.ProjectsAt F G w x y

lemma proj_one : P.Projects F G 1 (fun _ => 1) :=
  ⟨b.emptyWord, _, _, P.ident _, F.stable.aid _, funext fun _ => G.stable.aid _⟩

variable {P F G}
  {x x' : F.model.R} {y y' : Ω → G.model.R}

lemma ProjectsAt.up {w v : b.Word} (h : P.ProjectsAt F G w x y)
    (r : w.rows ⊆ v.rows) : P.ProjectsAt F G v x y := by
  obtain ⟨a,_,e,he⟩ := F.enlarge r
  obtain ⟨f,g,p,rfl,rfl⟩ := h
  exact ⟨_,_, (P.image e.inv).seq ((p.amp (a.objAt L)).seq (P.image e.hom)),
    F.move_up he f, funext fun t => G.move_up he (g t)⟩

namespace Projects

lemma common (h : P.Projects F G x y) (k : P.Projects F G x' y') :
    ∃ w, P.ProjectsAt F G w x y ∧ P.ProjectsAt F G w x' y' := by
  classical
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  obtain ⟨w,e⟩ := b.exists_word (u.rows ∪ v.rows)
  exact ⟨w,hu.up (by rw [e]; exact Finset.subset_union_left),
    hv.up (by rw [e]; exact Finset.subset_union_right)⟩

lemma eq (h : P.Projects F G x y) (k : P.Projects F G x' y) : x = x' := by
  obtain ⟨w,⟨f,g,p,rfl,rfl⟩,f',g',q,rfl,e⟩ := h.common k
  have : g' = g := funext fun t => G.stable.inj w (congrFun e t)
  subst g'
  rw [p.eq q]

lemma add (h : P.Projects F G x y) (k : P.Projects F G x' y') :
    P.Projects F G (x + x') (y + y') := by
  obtain ⟨w,⟨_,_,p,rfl,rfl⟩,_,_,q,rfl,rfl⟩ := h.common k
  exact ⟨w,_,_, p.add q, F.stable.add .., funext fun _ => G.stable.add ..⟩

lemma mul (h : P.Projects F G x y) (k : P.Projects F G x' y') :
    P.Projects F G (x * x') (y * y') := by
  obtain ⟨w,⟨_,_,p,rfl,rfl⟩,_,_,q,rfl,rfl⟩ := h.common k
  exact ⟨w,_,_, q.seq p, F.stable.seq .., funext fun _ => G.stable.seq ..⟩

lemma move (h : P.Projects F G x y) (a : b.Move) :
    P.Projects F G (F.model.move a x) (fun t => G.model.move a (y t)) := by
  obtain ⟨w,_,_,p,rfl,rfl⟩ := h
  exact ⟨w.move a,_,_,p, (F.stable.move ..).symm,
    funext fun _ => (G.stable.move ..).symm⟩

end Projects

end OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama

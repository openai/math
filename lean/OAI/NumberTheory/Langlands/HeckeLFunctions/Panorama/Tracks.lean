module

import OAI.NumberTheory.Langlands.PP.CutsBasic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Sees
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Cylinder
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.ScopeGraph

/-!
# Tracking arrow operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama

open scoped Ac
open Filter Topology

variable {C : Ac.{0}} [Tensor C]
  {S T : Scope C} {ι Ω : Type} {X Y Z : C}
  {P : Panorama S T ι Ω}

private lemma vertical (P : Panorama S T ι Ω) (X Y) :
    P.Sees (S.vertical X Y) (fun _ => T.vertical X Y) :=
  ((P.bot _).pre _).inf ((P.top _).pre _)

lemma image (P : Panorama S T ι Ω) (f : Mor X Y) :
    P.Tracks (S.i.map f) (fun _ => T.i.map f) := by
  unfold Tracks
  simp only [Scope.graph_map]
  exact (P.top _).map _

lemma ident (P : Panorama S T ι Ω) (X) :
    P.Tracks (aid (S.i X)) (fun _ => aid (T.i X)) := by
  simpa using P.image (aid X)

namespace Tracks

variable {f f' : S.A X Y} {g g' : Ω → T.A X Y}

lemma sees (h : P.Tracks f g) : P.Sees (S.graph f) (fun w => T.graph (g w)) := h

lemma eq (h : P.Tracks f g) (k : P.Tracks f' g) : f = f' :=
  S.graph_inj.mp (h.sees.eq k.sees)

lemma congr (h : P.Tracks f g) (k : P.Often fun w => g w = g' w) :
    P.Tracks f g' :=
  h.sees.congr (fun i => (k i).mono fun _ => congrArg _)

lemma seq (h : P.Tracks f g) {u : S.A Y Z} {v : Ω → T.A Y Z}
    (k : P.Tracks u v) :
    P.Tracks (f ≫ₐ u) (fun w => g w ≫ₐ v w) := by
  unfold Tracks
  simp only [Scope.graph_seq]
  exact ((h.sees.pre _).inf (k.sees.pre _)).map _

lemma add (h : P.Tracks f g) (k : P.Tracks f' g') :
    P.Tracks (f + f') (fun w => g w + g' w) := by
  unfold Tracks
  simp only [Scope.graph_add]
  exact ((h.sees.pre _).inf (k.sees.pre _)).map _

lemma amp (h : P.Tracks f g) (Z) :
    P.Tracks (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z)
      (f ▷ₐ S.i Z) (fun w => g w ▷ₐ T.i Z) := by
  unfold Tracks
  simp only [Scope.graph_whisker]
  exact (h.sees.cyl _).map _

lemma push (h : P.Tracks f g) {p : S.Cut X} {q : Ω → T.Cut X}
    (k : P.Sees p q) :
    P.Sees (S.push f p) (fun w => T.push (g w) (q w)) := by
  simp only [Scope.push_eq]
  exact (h.sees.inf (k.pre _)).map _

lemma rank (h : P.Tracks f g) (i) :
    Tendsto (fun m => T.rank (g (P.z i m))) P.U.f (𝓝 (S.rank f)) := by
  simp only [Scope.rank_eq]
  exact (h.push (P.top _)).rank _

end Tracks

namespace Visible
variable {f f' : Ω → T.A X Y}

lemma of_graph {p} (h : P.Sees p (fun w => T.graph (f w))) :
    P.Visible f := by
  have a := h.inf (P.vertical _ _)
  have b := h.sup (P.vertical _ _)
  simp only [Scope.graph_inf, Scope.graph_sup] at a b
  obtain ⟨g,rfl⟩ := S.exists_arrow (a.eq (P.bot _)) (b.eq (P.top _))
  exact ⟨g,h⟩

lemma seq (h : P.Visible f) {g : Ω → T.A Y Z} (k : P.Visible g) :
    P.Visible (fun w => f w ≫ₐ g w) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_,h.seq k⟩

lemma add (h : P.Visible f) (k : P.Visible f') :
    P.Visible (f + f') := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_,h.add k⟩

lemma amp (h : P.Visible f) (Z) :
    P.Visible (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (fun w => f w ▷ₐ T.i Z) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,h.amp Z⟩

lemma divide {d : Ω → T.A Z Y} {q : Ω → T.A X Z} (h : P.Visible f) (k : P.Visible d)
    (hq : P.Often fun w => q w ≫ₐ d w = f w ∧ ∃ e, d w ≫ₐ e = aid _) :
    P.Visible q := by
  obtain ⟨F,h⟩ := h
  obtain ⟨D,k⟩ := k
  have e : P.Sees (S.preimage (S.graph F) (S.graph D))
      (fun w => T.preimage (T.graph (f w)) (T.graph (d w))) :=
    ((h.sees.pre _).inf (k.sees.pre _)).map _
  apply of_graph
  exact e.congr fun i => (hq i).mono fun _ ⟨hq,_,hd⟩ => (T.graph_div hq hd).symm

lemma inverse (h : P.Visible f) {g : Ω → T.A Y X}
    (l : ∀ w, f w ≫ₐ g w = aid _) (r : ∀ w, g w ≫ₐ f w = aid _) :
    P.Visible g :=
  divide ⟨_,P.ident Y⟩ h fun _ => Eventually.of_forall fun _ => ⟨r _,_,l _⟩

variable [S.sys.Attained]

lemma deamp (h : P.Visible (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z)
    (fun w => f w ▷ₐ T.i Z)) (pos : 0 < T.sys.mass Z) :
    P.Visible f := by
  obtain ⟨_,h⟩ := h
  have e := h.sees.map ((tRight Z).bipIso X Y).inv
  simp only [Scope.graph_whisker, T.sys.map_inv_hom] at e
  obtain ⟨_,hx⟩ := e.descend pos
  exact of_graph hx

lemma limit {g : ℕ → Ω → T.A X Y} (h : ∀ n, P.Visible (g n))
    (k : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w, T.rank (g n w - f w) < ε) :
    P.Visible f := by
  choose a ha using h
  obtain ⟨_,h⟩ := Sees.limit (y := fun w => T.graph (f w)) (fun n => (ha n).sees) fun ε he =>
    (k _ (half_pos he)).mono fun _ hn w => by
      rw [Scope.dist_graph, mul_comm]
      exact (lt_div_iff₀ zero_lt_two).mp (hn w)
  exact of_graph h

end Visible

end OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama

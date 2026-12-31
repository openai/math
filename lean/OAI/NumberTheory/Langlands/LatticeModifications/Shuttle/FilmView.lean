module

public import OAI.NumberTheory.Langlands.DG.Underlying
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Echo
public import OAI.NumberTheory.Langlands.DG.Post

/-!
# Pulling prefix maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG


open DGCat

variable {K L M : Shape} {A B : DGCat.{0}}

lemma pullVert (r : L.Hom K) (x : L.Obj) (B : DGCat.{0}) :
    (r.pull B).h ⋙ (vert B x).h = (vert B (r.obj x)).h := by
  rw [← Strict.comp_h, r.vert_pull]

lemma postVert (F : Enh A B) (x : K.Obj) :
    (F.post K).h ⋙ (vert B x).h = (vert A x).h ⋙ F.h := by
  rw [← Strict.enh_h, ← Obj.comp_h, Strict.enh_comp, F.vert_post,
    Obj.comp_h, Strict.enh_h]

lemma postPull (F : Enh A B) (r : L.Hom K) :
    (F.post K).h ⋙ (r.pull B).h = (r.pull A).h ⋙ (F.post L).h := by
  rw [← Strict.enh_h, ← Obj.comp_h, Strict.enh_comp, F.pull_post,
    Obj.comp_h, Strict.enh_h]

namespace Glass

variable (F : Enh A B)

abbrev atPoint (x : K.Obj) : Glass (F.post K).h where
  L := A.Obj
  R := B.Obj
  left := (vert A x).h
  right := (vert B x).h
  post := F.h
  eq := (postVert ..).symm

abbrev part (r : L.Hom K) : Glass (F.post K).h where
  L := (L ⤇ A).Obj
  R := (L ⤇ B).Obj
  left := (r.pull A).h
  right := (r.pull B).h
  post := (F.post L).h
  eq := (postPull ..).symm

abbrev pointZoom (r : L.Hom K) (x : L.Obj) :
    (part F r).Zoom (atPoint F (r.obj x)) where
  l := (vert A x).h
  r := (vert B x).h
  hl := pullVert ..
  hr := pullVert ..
  commute := postVert ..

def partZoom {r : L.Hom K} (s : M.Hom L) {t : M.Hom K} (h : r.comp s = t) :
    (part F r).Zoom (part F t) where
  l := (s.pull A).h
  r := (s.pull B).h
  hl := by change (r.pull A).h ⋙ _ = (t.pull A).h; rw [← h,s.comp_pull, Strict.comp_h]
  hr := by change (r.pull B).h ⋙ _ = (t.pull B).h; rw [← h,s.comp_pull, Strict.comp_h]
  commute := postPull ..

end Glass

section

variable {V C W : Type} [Category.{0} V] [Category.{0} C] [Category.{0} W]
variable {F : V ⥤ C} {R : W ⥤ C}
variable {Y A₁ K₁ : ℕ ⥤ W} {i : A₁ ⟶ Y} {k : K₁ ⟶ Y}

lemma Film.Seen.echo {p : Film F R i k} {g : Glass F} {s : ℕ} {f}
    (hf : p.Seen g s f) (b : IsIso (g.right.map (p.bet s)))
    (h : ∀ m, m ≫ g.left.map (p.v.app s) = g.left.map (p.u.app s) → IsIso m) :
    Echo (g.right.map (R.map f)) (g.right.map (p.stamp s)) := by
  obtain ⟨m,n,e⟩ := hf
  have := h m n
  have : IsIso (g.apply m) := (send_isIso _ _).mpr (by infer_instance)
  exact (Echo.square _ _ e.symm).symm

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

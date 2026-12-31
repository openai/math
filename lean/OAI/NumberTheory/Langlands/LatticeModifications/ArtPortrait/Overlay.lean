module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.MarginPlan
public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Filter
public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Field

import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Show

/-! Gluing isomorphisms across overlaps, including comparison of Picard classes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

variable {k : Type} [Field k] {V W X Y Z : Space k} {G : GD V} {H : GD W}

private lemma pull_equal {f g : V ⟶ X} {I : GD X} (F : G.Map I f) (L : G.Map I g)
    (h : f = g) (e : F.arr = L.arr) : EPicR.pull F = EPicR.pull L := by
  cases h; cases F; cases L; cases e; rfl

private lemma pull_same {f g : V ⟶ X} (F : G.Map (GD.discrete X) f)
    (L : G.Map (GD.discrete X) g) (h : f = g) :
    EPicR.pull F = EPicR.pull L := by
  cases h
  exact pull_equal F L rfl (Space.hom_ext fun _ a ↦ (F.src a).trans (L.src a).symm)

lemma tint_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : PrismHue Z) :
    tint f (tint g x) = tint (f ≫ g) x := by
  rw [tint,tint,← EPicR.pull_comp,tint,pull_same _ _ (rfl : f ≫ g = _)]

variable {f : V ⟶ X} {g : W ⟶ Y}

abbrev du (G : GD V) (f : V ⟶ X) (u : Subsp X) :=
  G.restrict (u.preimage f).ι

abbrev rim (G : GD V) (f : V ⟶ X) (u : Subsp X) :=
  G.restrictMap (u.preimage f).ι

private def cut (F : G.Map (GD.discrete X) f) (u : Subsp X) :
    (du G f u).Map (GD.discrete _) (u.preimageMap f) where
  arr := (du G f u).src ≫ u.preimageMap f
  src _ := rfl
  tgt a := by
    have h := a.edge.push F
    exact Subtype.ext (h.src.symm.trans h.tgt)
  comp _ _ _ := rfl

private lemma exact_cut (h : Honest G f) (u : Subsp X) :
    Honest (du G f u) (u.preimageMap f) := by
  intro A x y e
  obtain ⟨a,ha,t⟩ := h x.1 y.1 (congrArg u.ι.app e)
  exact ⟨⟨x,y,a,ha⟩,⟨rfl,rfl⟩,fun b hb ↦ GD.Restrict.Arrow.ext hb.src hb.tgt
    (t _ (hb.push (rim G f u)))⟩

private lemma forward [Zariski Y] (L : H.Map (GD.discrete Y) g)
    (h : Honest G f) (s : ZarSurj f) {p : V ⟶ W} (P : G.Map H p) :
    ∃ a, f ≫ a = p ≫ g :=
  s.exists_desc _ (fun x y e ↦ by
    obtain ⟨_,hb⟩ := (h x y e).exists
    have he := hb.push (P.trans L)
    exact he.src.symm.trans he.tgt)

private lemma match_spaces [Zariski X] [Zariski Y]
    (F : G.Map (GD.discrete X) f) (L : H.Map (GD.discrete Y) g)
    (h : Honest G f) (h' : Honest H g) (s : ZarSurj f) (s' : ZarSurj g)
    (p : V ≅ W) (P : G.Map H p.hom) (Q : H.Map G p.inv) :
    ∃ e : X ≅ Y, f ≫ e.hom = p.hom ≫ g := by
  obtain ⟨a,ha⟩ := forward L h s P
  obtain ⟨b,hb⟩ := forward F h' s' Q
  refine ⟨⟨a,b,s.hom_ext ?_,s'.hom_ext ?_⟩,ha⟩
  · rw [← Category.assoc,ha,Category.assoc,hb,Iso.hom_inv_id_assoc,Category.comp_id]
  · rw [← Category.assoc,hb,Category.assoc,ha,Iso.inv_hom_id_assoc,Category.comp_id]

private lemma cut_comp (F : G.Map (GD.discrete X) f) (u : Subsp X) (x : PrismHue X) :
    EPicR.pull (cut F u) (tint u.ι x) = EPicR.pull (rim G f u) (EPicR.pull F x) := by
  rw [tint,← EPicR.pull_comp, ← EPicR.pull_comp]
  exact LinearMap.congr_fun (pull_same _ _ (by rfl)) _

lemma overlay (d : Descent)
    (F : G.Map (GD.discrete X) f) (L : H.Map (GD.discrete Y) g)
    (h : Honest G f) (h' : Honest H g) (s : ZarSurj f) (s' : ZarSurj g)
    {u : Subsp X} {v : Subsp Y} [Zariski u.space] [Zariski v.space]
    (p : (u.preimage f).space ≅ (v.preimage g).space)
    (P : (du G f u).Map (du H g v) p.hom)
    (Q : (du H g v).Map (du G f u) p.inv)
    {I : GD Z} {j : V ⟶ Z} {j' : W ⟶ Z}
    (i : G.Map I j) (i' : H.Map I j')
    (eq : (u.preimage f).ι ≫ j = p.hom ≫ (v.preimage g).ι ≫ j')
    (sq : ((rim G f u).trans i).arr = (P.trans ((rim H g v).trans i')).arr)
    {x : PrismHue X} {y : PrismHue Y} {z : EPicR I}
    (mx : EPicR.pull F x = EPicR.pull i z) (my : EPicR.pull L y = EPicR.pull i' z) :
    ∃ e : u.space ≅ v.space, tint u.ι x = tint e.hom (tint v.ι y) := by
  have h₁ : Honest _ _ := exact_cut h u
  have h₂ : Honest _ _ := exact_cut h' v
  obtain ⟨e,he⟩ := match_spaces (cut F u) (cut L v) h₁ h₂ (pane u s) (pane v s') p P Q
  refine ⟨e,?_⟩
  have b : Function.Bijective (EPicR.pull (cut F u)) :=
    bijective_coeff (d _ (pane u s) h₁)
  apply b.1
  rw [cut_comp,mx, ← EPicR.pull_comp,
    pull_equal ((rim G f u).trans i) (P.trans ((rim H g v).trans i')) eq sq,
    EPicR.pull_comp, EPicR.pull_comp, ← my, ← cut_comp,
    ← EPicR.pull_comp]
  unfold tint
  rw [← EPicR.pull_comp (cut F u)]
  exact LinearMap.congr_fun (pull_same _ _ he.symm) _

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

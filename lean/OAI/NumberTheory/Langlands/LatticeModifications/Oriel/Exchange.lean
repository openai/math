module

public import OAI.NumberTheory.Langlands.LatticeModifications.Part
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Inlet

/-!
# Two signal carries through a dense scene
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel
open _root_.CategoryTheory DG Emission

set_option backward.isDefEq.lazyProjDelta false

variable {A B C D X Y : Type} [Category A] [Category B]
  [Category C] [Category D] [Category X] [Category Y]
variable {G G' : Graph} {S : Signal G G'} {x : G.Rep A}

/-- Two signal carries move any arrow to the same arrow (up to iso), when
the functors are determined on the indicated generators. -/
theorem same_carry (full : S.Full) {F F' : A ⥤ B} {y : G'.Rep B}
    (c : S.Carry (x.post F) y) (c' : S.Carry (x.post F') y)
    (exts : Across.Extends x F F')
    {w : G.Obj} {U : A} (f : U ⟶ x.obj w) :
    Same (F.map f ≫ (c.iso w).hom) (F'.map f ≫ (c'.iso w).hom) := by
  obtain ⟨k, hk⟩ := exts (Signal.Carry.compare full c c')
  have e := (Same.of_iso F F' k f).post (c'.iso w).hom
  have g : k.hom.app (x.obj w) = (c.iso w).hom ≫ (c'.iso w).inv := hk w
  rwa [g, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at e

/-- Signal exchange with a commuting square at the target of the tickets.

* `A`, `B`: bare venues and `F` the arrow between them.
* `C`, `D`: paid venues with `J`.
* `X`, `Y`: deferred paid venues with `H`.
* `M`, `N`: tickets. -/
theorem exchange (full : S.Full)
    {F : A ⥤ B} {J : C ⥤ D} {H : X ⥤ Y}
    {d : C ⥤ X} {d' : D ⥤ Y} {M : A ⥤ X} {N : B ⥤ Y}
    {x' : G'.Rep B} {y : G.Rep C} {y' : G'.Rep D}
    (k : d ⋙ H ≅ J ⋙ d')
    (exts : Across.Extends x (F ⋙ N) (M ⋙ H))
    (sf : S.Carry (x.post F) x')
    (sj : S.Carry (y.post J) y')
    (i : x.post M ≅ y.post d)
    (j : x'.post N ≅ y'.post d')
    {w : G.Obj} {U : A} {V : C} {V' : D}
    {f : U ⟶ x.obj w}
    {g : V ⟶ y.obj w} {g' : V' ⟶ y'.obj (S.v w)}
    (hi : Same (M.map f ≫ i.hom.app w) (d.map g))
    (hj : Same (J.map g ≫ (sj.iso w).hom) g') :
    Same (N.map (F.map f ≫ (sf.iso w).hom) ≫ j.hom.app _) (d'.map g') := by
  let c : S.Carry (x.post (F ⋙ N)) (y'.post d') :=
    (sf.post N).right j.symm
  let t : (y.post d).post H ≅ (y.post J).post d' := y.postIso k
  let c' : S.Carry (x.post (M ⋙ H)) (y'.post d') :=
    ((sj.post d').left t).left (Graph.Rep.isoPost i H)
  rw [N.map_comp, Category.assoc]
  refine (same_carry full c c' exts f).trans ?_
  change Same (H.map (M.map f) ≫ H.map (i.hom.app w) ≫
    k.hom.app _ ≫ d'.map (sj.iso w).hom) _
  rw [← Category.assoc, ← H.map_comp]
  refine ((hi.map H).post _).trans ?_
  rw [← Category.assoc]
  refine ((Same.of_iso _ _ k g).post _).trans ?_
  have h := hj.map d'
  rw [d'.map_comp] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel

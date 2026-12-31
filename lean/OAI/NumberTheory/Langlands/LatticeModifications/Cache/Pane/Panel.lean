module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Aisle

/-! Coupon observations on an aisle.
Bridges between observing a row, observing after pointwise postcomposition,
and the two ways of staring at a slot. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory DG Rees

private theorem id_sq {X : Type} [SmallCategory X] {x y : X} {f g : x ⟶ y} (h : f = g) :
    f ≫ 𝟙 y = 𝟙 x ≫ g := by simp [h]

attribute [local irreducible] postMap DGCat.instCategoryObj

variable {A M : Type} [SmallCategory A] [Preadditive A] [Linear ℚ A]
    {D C : DGCat.{0}}
    (r : Aisle A) (a : Nick M (cpx A) (r.K ⤇ D))

/-- Positive rows. -/
@[instance_reducible]
def panel : Pad r.d ⥤ Row M D.Obj :=
  (a.map (r.glance D)).play

lemma panel_cash (x) (m) :
    ((panel r a).obj x).cash m =
    atV (atV (a.cash m) ((cpx.ι A).obj x.s)) (r.curtain.vertex x.x) :=
  r.glance_app _ _

/-- Read by first switching on a vertex, then evaluating. -/
def plate (x) :
    (panel r a).obj x ≅
      (a.post (vert _ (r.curtain.vertex x.x)).enh).eval ((cpx.ι A).obj x.s) :=
  Row.isoMk (.refl _) (.refl _) fun m => by
    refine id_sq ((panel_cash r a x m).trans ?_)
    let V := vert D (r.curtain.vertex x.x)
    exact ((atV_postMap V.enh (a.cash m) ((cpx.ι A).obj x.s)).trans (Strict.enh_h_map _ _)).symm

variable (b : Nick M (cpx A) C) (i : Enh C (r.K ⤇ D))

/-- Read by evaluating before a look. -/
def receipt (x) :
    (panel r (b.post i)).obj x ≅
      (b.eval ((cpx.ι A).obj x.s)).map (i.h ⋙ (vert _ (r.curtain.vertex x.x)).h) :=
  Row.isoMk (.refl _) (.refl _) fun m => by
    refine id_sq ((panel_cash r (b.post i) x m).trans ?_)
    exact congrArg (fun u => atV u (r.curtain.vertex x.x))
      (atV_postMap i (b.cash m) ((cpx.ι A).obj x.s))

variable (e : Enh D C)

private lemma row_ext {X Y : Type} [SmallCategory X] [SmallCategory Y]
    {u v : Row M (X ⥤ Y)}
    (s : u.src = v.src) (t : u.tgt = v.tgt)
    (c : ∀ m x, (u.cash m).app x ≍ (v.cash m).app x) :
    u = v := by
  cases u
  cases v
  cases s
  cases t
  exact congrArg _ (funext fun m => NatTrans.ext (funext fun x => eq_of_heq (c m x)))

private lemma functor_ext {X Y : Type} [SmallCategory X] [SmallCategory Y]
    {F G : X ⥤ Row M Y}
    (s : F ⋙ Row.srcF = G ⋙ Row.srcF) (t : F ⋙ Row.tgtF = G ⋙ Row.tgtF)
    (c : ∀ m x, (F.obj x).cash m ≍ (G.obj x).cash m) :
    F = G :=
  congrArg Row.play (show Row.pack F = Row.pack G from row_ext s t c)

private lemma post_cash (m x) :
    ((panel r (a.post (e.post r.K))).obj x).cash m ≍
     ((panel r a ⋙ Row.mapF e.h).obj x).cash m := by
  exact heq_of_eq (by
    refine (panel_cash r _ x m).trans (Eq.trans ?_ (congrArg e.h.map (panel_cash r a x m).symm))
    change atV (atV (postMap (e.post r.K) (a.cash m)) ((cpx.ι A).obj x.s))
      (r.curtain.vertex x.x) = _
    rw [atV_postMap, atV_post_enh])

attribute [local irreducible] DGCat.Obj.comp DGCat.Obj.post Aisle.glance

lemma panel_post :
    panel r (a.post (e.post r.K)) = panel r a ⋙ Row.mapF e.h :=
  functor_ext (r.glance_post a.src e) (r.glance_post a.tgt e) (post_cash r a e)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

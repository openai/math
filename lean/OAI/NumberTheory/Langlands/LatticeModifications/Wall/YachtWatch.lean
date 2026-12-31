module

public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
public import OAI.NumberTheory.Langlands.AG.GD.Action

/-! # Reframings with a payload coordinate -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R}
    {X Y F : Space R.k} {l m : ℕ∞} {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs}
    {P : Reframe l q} {Q : Reframe m r}
    {f : X ⟶ Y}

namespace Reframe

variable (e : P.Equivariant Q f) (p : Q.gd.Action (prod.fst (Y := F)))

/-- The extra coordinate transforms as prescribed. -/
structure Watches (v : X ⟶ F) : Prop where
  act {A} (a : P.gd.arr A) :
    v.app (P.gd.tgt.app a) =
      (p.act (e.map.arr.app a) ((prod.lift f v).app (P.gd.src.app a)) rfl).2

namespace Watches
variable {e p} {v : X ⟶ F} (w : Watches e p v)

def map : GD.Map P.gd p.gd (prod.lift f v) where
  arr := pb.lift e.map.arr (P.gd.src ≫ prod.lift f v) rfl
  src _ := rfl
  tgt a := Prod.ext ((p.app_act ..).trans (e.map.tgt a)) (w.act a).symm
  comp _ _ _ := Subtype.ext (Prod.ext (e.map.comp ..) rfl)

variable {Z : Space R.k} {t : Z ⟶ S.inputs} {n : ℕ∞} {T : Reframe n t} {g : Z ⟶ X}

include w

lemma pre (d : T.Equivariant P g) : Watches (d.trans e) p (g ≫ v) := by
  constructor
  intro _ a
  rw [comp_app, ← d.map.tgt, w.act]
  exact congrArg Prod.snd (p.act_congr (Arrow.ext rfl (Actor.lower_lower ..)) rfl)

lemma pre_arr (d : T.Equivariant P g) :
    (w.pre d).map.arr = d.map.arr ≫ w.map.arr :=
  hom_ext fun _ _ => Subtype.ext (Prod.ext (Arrow.ext rfl (Actor.lower_lower ..).symm) rfl)

lemma post {F' : Space R.k} {p' : Q.gd.Action (prod.fst (Y := F'))} {h : F ⟶ F'}
    (u : p.Equivariant p' (GD.refl _) (prod.map (𝟙 _) h)) :
    Watches e p' (v ≫ h) where
  act a := by
    rw [comp_app, w.act]
    exact congrArg Prod.snd (u.act _ _ _)

end Watches

/-- Travel by the effective payload action over the reframing arrow. -/
def tow {A} (a : P.gd.arr A) (x : F A) : F A :=
  (p.act (e.map.arr.app a) (f.app (P.gd.src.app a), x) rfl).2

open GD

lemma tow_lands {A} (a : P.gd.arr A) (x : F A) :
    p.act (e.map.arr.app a) (f.app (P.gd.src.app a), x) rfl =
      (f.app (P.gd.tgt.app a), tow e p a x) :=
  Prod.ext ((p.app_act ..).trans (e.map.tgt a)) rfl

lemma map_tow {A B} (φ : A ⟶ B) (a : P.gd.arr A) (x : F A) :
    F.map φ (tow e p a x) = tow e p (P.gd.arr.map φ a) (F.map φ x) := by
  unfold tow
  refine (congrArg Prod.snd (p.act_map φ _ _ _)).symm.trans (congrArg Prod.snd ?_)
  exact p.act_congr (e.map.arr.naturality ..).symm (Prod.ext (f.naturality ..).symm rfl)

lemma tow_id {A} (z : X A) (x : F A) :
    tow e p (P.gd.id.app z) x = x := by
  unfold tow
  change _ = (f.app z, x).2
  apply congrArg Prod.snd
  refine (p.act_congr ?_ rfl).trans (p.act_id (f.app z) _ rfl)
  exact Arrow.ext rfl (map_one _)

lemma tow_comp {A} (a b : P.gd.arr A) (h) (x : F A) :
    tow e p (P.gd.comp a b h) x = tow e p b (tow e p a x) := by
  unfold tow
  apply congrArg Prod.snd
  refine (p.act_congr (e.map.comp ..) rfl).trans ((p.act_comp _ _ _ _ rfl).trans ?_)
  exact p.act_congr rfl ((tow_lands e p a x).trans (Prod.ext (congrArg f.app h) rfl))

def deck : Stage P where
  space := X ×ₛ F
  map := prod.fst
  input := prod.fst ≫ q
  act := {
    act := fun a x h => (P.act a x.1 h, tow e p ⟨x.1, a, h⟩ x.2)
    app_act := fun _ _ _ => P.app_act ..
    map_act := fun _ _ _ _ => Prod.ext (P.map_act ..) (map_tow ..)
    act_one := fun _ => Prod.ext (P.act_one _) (tow_id ..)
    act_mul := fun a b x ha hb => Prod.ext (P.act_mul _ _ _ ha hb)
      (tow_comp e p ⟨x.1, b, hb⟩ ⟨P.act b _ hb, a, by rw [app_act]; exact ha⟩ rfl _) }
  equivariant := equivariant_mk (fun _ => rfl) (fun _ _ _ => rfl)

abbrev deckView : (deck e p).space ⟶ F := prod.snd (X := X) (Y := F)

lemma watches_deck :
    Watches ((deck e p).equivariant.trans e) p (deckView e p) where
  act _ := rfl


variable {F' : Space R.k} (p' : Q.gd.Action (prod.fst (Y := F'))) (h : F ⟶ F')

def deckMap : (deck e p).space ⟶ (deck e p').space :=
  prod.map (𝟙 X) h

variable {p p' h}

lemma equivariant_deckMap (u : p.Equivariant p' (GD.refl _) (prod.map (𝟙 _) h)) :
    (deck e p).act.Equivariant (deck e p').act (deckMap e p p' h) :=
  equivariant_mk (fun _ => rfl) (fun a x hx =>
    let yy := u.act (e.map.arr.app ⟨_, a, hx⟩) (f.app x.1, x.2) rfl
    let y := congrArg Prod.snd yy
    Prod.ext rfl y)

lemma deck_square (u : p.Equivariant p' (GD.refl _) (prod.map (𝟙 _) h)) :
    (watches_deck e p).map.arr ≫ u.map.arr =
      (equivariant_deckMap e u).map.arr ≫ (watches_deck e p').map.arr := by
  apply hom_ext
  intro _ a
  exact Subtype.ext (Prod.ext (Arrow.ext rfl (Actor.lower_lower ..).symm) rfl)

end Reframe

lemma Layer.yacht_base (O : Layer S) : (O.reframe 0).Equivariant (S.atlasAct _) O.base :=
  Reframe.equivariant_mk
    (fun _ => (Trait.zero_eval (A := R.Coord _) _).symm)
    (fun _ _ _ => (O.base_lift ..).trans
      (Actor.Fits.act_congr _ (Trait.zero_eval (A := R.Coord _) _)))

lemma Layer.yacht_one (O : Layer S) (h : (1:ℕ∞) ≤ O.level) :
    (O.reframe 0).Equivariant (S.atlasAct 1) (O.base ≫ S.forget h) :=
  O.yacht_base.trans (S.equivariant_forget h)

lemma Model.yacht_one {O : Layer S} (X : Model O 0) (h : (1:ℕ∞) ≤ O.level) :
    X.act.Equivariant (S.atlasAct 1) (X.map ≫ O.base ≫ S.forget h) :=
  X.equivariant.trans (O.yacht_one h)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

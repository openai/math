module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas
public import OAI.NumberTheory.Langlands.AG.GD.Basic

/-!
# Reframing actions

A space over the input parameters to tags can have an action of
changes of frame. Associated groupoid and equivariant maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Shape

variable {R : Roster} {S : Shape R}
  {X : Space R.k}

/-- Reframing action. -/
structure Reframe (l : ℕ∞) (q : X ⟶ S.inputs) where
  act {A} (a : S.Actor l A) (x : X A) (h : a.Fits (q.app x)) : X A
  app_act {A} (a : S.Actor l A) (x : X A) (h) : q.app (act a x h) = q.app x
  map_act {A B} (f : A ⟶ B) (a : S.Actor l A) (x : X A) (h) :
    X.map f (act a x h) =
      act (Actor.map f a) (X.map f x) (by rw [q.naturality]; exact h.map f)
  act_one {A} (x : X A) : act 1 x (Actor.fits_one _) = x
  act_mul {A} (a b : S.Actor l A) (x : X A) (ha : a.Fits (q.app x)) (hb : b.Fits (q.app x)) :
    act (a*b) x (ha.mul hb) = act a (act b x hb) (by rwa [app_act])

namespace Reframe

attribute [simp] app_act map_act act_one

variable {l : ℕ∞} {q : X ⟶ S.inputs} (P : Reframe l q)
  {A B : R.Alg}


lemma act_congr {a b : S.Actor l A} {x y : X A} {h k}
    (e : a = b) (e' : x = y) : P.act a x h = P.act b y k := by
  cases e; cases e'; rfl

lemma act_inv {a : S.Actor l A} {x : X A} {h k} :
    P.act a⁻¹ (P.act a x h) k = x := by
  simpa using (P.act_mul _ _ _ h.inv h).symm

/-- Arrow. -/
@[ext]
structure Arrow (l : ℕ∞) (q : X ⟶ S.inputs) (A : R.Alg) where
  src : X A
  actor : S.Actor l A
  fits : actor.Fits (q.app src)

/-- Space of arrows. -/
def arrows (l : ℕ∞) (q : X ⟶ S.inputs) : Space R.k where
  obj := Arrow l q
  map f a := ⟨X.map f a.src, Actor.map f a.actor, by rw [q.naturality]; exact a.fits.map f⟩
  map_id _ := Arrow.ext (X.map_id _) (Actor.map_id _)
  map_comp _ _ _ := Arrow.ext (X.map_comp ..) (Actor.map_comp ..)

def src (l : ℕ∞) (q : X ⟶ S.inputs) : arrows l q ⟶ X where
  app := Arrow.src
  naturality _ _ := rfl

def tgt : arrows l q ⟶ X where
  app a := P.act _ _ a.fits
  naturality _ _ := (P.map_act ..).symm

def unit (l : ℕ∞) (q : X ⟶ S.inputs) : X ⟶ arrows l q where
  app x := ⟨x, 1, Actor.fits_one _⟩
  naturality _ _ := Arrow.ext rfl (map_one _).symm


def inv : arrows l q ⟶ arrows l q where
  app a := ⟨P.act _ _ a.fits, a.actor⁻¹, by rw [app_act]; exact a.fits.inv⟩
  naturality _ _ := Arrow.ext (P.map_act ..).symm (map_inv ..).symm

lemma fits_left {a b : Arrow l q A} (h : P.tgt.app a = b.src) :
    b.actor.Fits (q.app a.src) := by
  rw [← P.app_act _ _ a.fits]
  change b.actor.Fits (q.app (P.tgt.app a))
  rw [h]; exact b.fits

/-- Action groupoid. -/
def gd : GD X where
  arr := arrows l q
  src := src l q
  tgt := P.tgt
  id := unit l q
  inv := P.inv
  comp a b h := ⟨a.src, b.actor*a.actor, (P.fits_left h).mul a.fits⟩
  map_comp _ _ _ _ := Arrow.ext rfl (map_mul ..)
  src_id _ := rfl
  tgt_id _ := P.act_one _
  src_inv _ := rfl
  tgt_inv _ := P.act_inv
  src_comp _ _ _ := rfl
  tgt_comp a _ h := (P.act_mul _ _ _ (P.fits_left h) a.fits).trans (P.act_congr rfl h)
  id_comp _ _ h := Arrow.ext ((P.act_one _).symm.trans h) (mul_one _)
  comp_id _ _ _ := Arrow.ext rfl (one_mul _)
  comp_inv _ _ := Arrow.ext rfl (inv_mul_cancel _)
  inv_comp _ _ := Arrow.ext rfl (mul_inv_cancel _)
  assoc _ _ _ _ _ := Arrow.ext rfl (mul_assoc ..).symm


variable {Y Z : Space R.k} {m n : ℕ∞} {r : Y ⟶ S.inputs} {t : Z ⟶ S.inputs}

structure Equivariant (P : Reframe l q) (Q : Reframe m r) (f : X ⟶ Y) : Prop where
  le : m ≤ l
  inputs {A : _} (x : X A) : r.app (f.app x) = q.app x
  action {A : _} (a : S.Actor l A) (x : X A) (h) :
    f.app (P.act a x h) =
      Q.act (Actor.lower le a) (f.app x) (by rw [inputs]; exact h.lower _)

lemma equivariant_id : P.Equivariant P (𝟙 X) :=
  ⟨le_rfl, fun _ => rfl, fun a _ _ => P.act_congr (Actor.lower_refl a).symm rfl⟩

namespace Equivariant

variable {P} {Q : Reframe m r} {Q' : Reframe n t} {f : X ⟶ Y} {g : Y ⟶ Z}
  (hf : P.Equivariant Q f)

include hf

lemma trans (hg : Q.Equivariant Q' g) : P.Equivariant Q' (f ≫ g) where
  le := hg.le.trans hf.le
  inputs _ := (hg.inputs _).trans (hf.inputs _)
  action _ _ _ := by
    simp only [Space.comp_app, hf.action, hg.action]
    exact Q'.act_congr (Actor.lower_lower ..) rfl


def arrowMap : arrows l q ⟶ arrows m r where
  app a := ⟨f.app a.src, Actor.lower hf.le a.actor, by rw [hf.inputs]; exact a.fits.lower _⟩
  naturality _ _ := Arrow.ext (f.naturality ..) (Actor.lower_map ..)

def map : GD.Map P.gd Q.gd f where
  arr := hf.arrowMap
  src _ := rfl
  tgt _ := (hf.action ..).symm
  comp _ _ _ := Arrow.ext rfl (map_mul ..)

end Equivariant

variable {P} {Q : Reframe l r} {f : X ⟶ Y}

lemma Equivariant.act (hf : P.Equivariant Q f) (a : S.Actor l A) (x : X A) (h) :
    f.app (P.act a x h) = Q.act a (f.app x) (by rwa [hf.inputs]) := by
  simpa using hf.action a x h

lemma equivariant_mk (e : ∀ {A} (x : X A), r.app (f.app x) = q.app x)
    (h : ∀ {A} (a : S.Actor l A) (x : X A) (h),
      f.app (P.act a x h) = Q.act a (f.app x) (by rwa [e])) :
    P.Equivariant Q f :=
  ⟨le_rfl, e, fun _ _ _ => (h ..).trans (Q.act_congr (Actor.lower_refl _).symm rfl)⟩

end Reframe

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Needle
public import OAI.NumberTheory.Langlands.AG.GD.Airy

/-!
# Shaking marked sections

The `Exact` property gives section-level transport operators on the
space of shake arrows (`rock`). They are compatible with the
unperturbed edge action on the special fibre.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

namespace Needle
variable {O : Layer S} {hl : 0 < (O.level:ℕ∞)} {T : Trait S} {f : Fan S}
variable (P : Needle O hl T f) (N : Precision S)

@[ext]
structure Jolt (A : R.Alg) where
  x : P.space A
  e : S.inputs A
  a : S.Animator O.level A
  visit : P.Visits N x e a

def rock : Space R.k where
  obj := P.Jolt N
  map φ z := ⟨_, _, _, z.visit.map φ⟩
  map_id z := Jolt.ext (P.space.map_id z.x) (S.inputs.map_id z.e) (Animator.map_id z.a)
  map_comp φ ψ z := Jolt.ext (P.space.map_comp φ ψ z.x) (S.inputs.map_comp φ ψ z.e)
    (Animator.map_comp φ ψ z.a)

def root : P.rock N ⟶ P.space where
  app z := z.x
  naturality _ _ := rfl

variable {P N} {A B : R.Alg} (z : P.rock N A)

lemma jolt_fits (h : P.sil.t.app z.x = (0 : R.Coord A)) :
    z.a.a.Fits 0 := by
  have w := z.visit.1
  rwa [h, T.adjust_at_zero] at w

def twig (h : P.sil.t.app z.x = (0 : R.Coord A)) : P.farm.gd.arr A :=
  ⟨((f.air T hl).cast z.a.a (jolt_fits z h), z.x), h.symm⟩

namespace Shake
variable (k : P.Shake N)

def dest : P.rock N ⟶ P.space where
  app z := k.lift _ _ _ z.visit
  naturality _ _ := (k.natural ..).symm

lemma edge (z : P.rock N A) (h : P.sil.t.app z.x = (0 : R.Coord A)) :
    P.farm.gd.Edge (twig z h) z.x (k.dest.app z) :=
  ⟨rfl, (k.special _ _ _ z.visit h).choose_spec⟩

lemma dest_t (z : P.rock N A) :
    P.sil.t.app (k.dest.app z) = P.sil.t.app z.x := by
  change O.t.app (P.sil.map.app (k.lift _ _ _ _)) = _
  erw [k.over, O.t_lift]
  rfl

/-- Transport of a marked section, agreeing with the special-fibre action. -/
def Carries (L : ELine P.farm.gd) (s : L.sheaf.val.Sec) : Prop :=
  ∃ u : (QC.pull (P.root N)).obj L.sheaf.val ≅ (QC.pull k.dest).obj L.sheaf.val,
    (∀ {A} (z : P.rock N A), u.hom.app z (s.eval z.x) = s.eval (k.dest.app z)) ∧
    ∀ {A} (z : P.rock N A) h v,
      u.hom.app z v = L.sheaf.act (k.edge z h) v

structure Exact : Prop where
  boundary : k.Carries P.hyper (f.boundary.pull P.dir)
  vertical (L : VLine P.farm.param) {s} (hs : L.Extends s) : k.Carries L.line s

end Shake

variable (P N)

structure Resilient : Prop where
  shake : ∃ k : P.Shake N, k.Exact

structure Rocking : Prop where
  airy : P.farm.gd.Airy
  open_map {X Y : Space R.k} {a : X ⟶ P.rock N} {b : X ⟶ Y} {g : Y ⟶ P.space} :
    IsPullback a b (P.root N) g → Charted Y → Charted X ∧ IsOpenMap (Space.ptMap b)

end Needle

class RockAPI (S : Shape R) : Prop where
  rocking {O : Layer S} {hl T f} (P : Needle O hl T f) (N : Precision S) : P.Rocking N

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

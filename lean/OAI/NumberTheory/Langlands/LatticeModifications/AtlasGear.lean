module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAction
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesGear

/-! # In-context pair over universal atlas -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space chain

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} (σ : E ≃ E)
  (A u v B : List (Step n E)) (l : ℕ∞)

def uGear :=
  pb (gear.fst p k A u v B)
    (returnLeg.path _ l (latSpace.F p k n 1 σ) (𝟙 _))

namespace uGear

def fst : uGear p k σ A u v B l ⟶ uAtlas p k σ (A ++ (u ++ B)) l := pb.snd ..

def body : uGear p k σ A u v B l ⟶ gear p k A u v B := pb.fst ..

def core : uGear p k σ A u v B l ⟶ pair p k u v := body .. ≫ gear.core ..

lemma isPullback :
    IsPullback (body p k σ A u v B l) (fst ..) (gear.fst ..) (returnLeg.path ..) :=
  pb.isPullback ..

lemma core_isPullback :
    IsPullback (core p k σ A u v B l) (fst ..) (pair.fst ..) (returnLeg.path .. ≫ mid ..) :=
  (isPullback ..).paste_horiz (gear.isPullback ..)

def base : uGear p k σ A u v B l ⟶ latSpace p k n E := fst .. ≫ returnLeg.base ..

variable {p k σ A u v B l} in
@[reassoc]
lemma fst_path :
    fst p k σ A u v B l ≫ returnLeg.path .. = body .. ≫ gear.fst .. :=
  (isPullback ..).w.symm

def snd : uGear p k σ A u v B l ⟶ uAtlas p k σ (A ++ (v ++ B)) l :=
  returnLeg.lift (fst .. ≫ returnLeg.base ..)
    (body .. ≫ gear.snd ..) (fst .. ≫ returnLeg.clutch ..)
    (by
      rw [Category.assoc, ← gear.full_snd, Category.assoc, ← pair.condition_src,
        ← Category.assoc (gear.full ..), gear.full_fst, ← fst_path_assoc, returnLeg.src,
        Category.assoc])
    (by simp) (by
      rw [Category.assoc, returnLeg.finish, fst_path_assoc, Category.assoc,
        ← gear.full_snd, Category.assoc, ← pair.condition_tgt,
        ← Category.assoc (gear.full ..), gear.full_fst])

variable {p k σ A u v B l} {X : Space k}

@[reassoc] lemma snd_path : snd p k σ A u v B l ≫ returnLeg.path .. =
    body .. ≫ gear.snd .. := rfl

lemma hom_ext {f g : X ⟶ uGear p k σ A u v B l} (h : f ≫ fst .. = g ≫ fst ..)
    (h' : f ≫ snd .. = g ≫ snd ..) : f = g :=
  (isPullback ..).hom_ext (gear.ext
    (by rw [Category.assoc, Category.assoc, ← fst_path, ← Category.assoc, h]; rfl)
    (by rw [Category.assoc, Category.assoc, ← snd_path, ← Category.assoc, h']; rfl)) h

section
variable (a : X ⟶ uAtlas p k σ (A ++ (u ++ B)) l)
  (b : X ⟶ uAtlas p k σ (A ++ (v ++ B)) l)
  (hb : a ≫ returnLeg.base .. = b ≫ returnLeg.base ..)
  (hc : a ≫ returnLeg.clutch .. = b ≫ returnLeg.clutch ..)
  (hl : a ≫ returnLeg.path .. ≫ left .. = b ≫ returnLeg.path .. ≫ left ..)
  (hr : a ≫ returnLeg.path .. ≫ right .. ≫ right .. = b ≫ returnLeg.path .. ≫ right .. ≫ right ..)

def lift : X ⟶ uGear p k σ A u v B l :=
  pb.lift (gear.lift (f := a ≫ returnLeg.path ..) (g := b ≫ returnLeg.path ..) hl hr) a
    rfl

@[reassoc] lemma lift_fst : lift a b hl hr ≫ fst .. = a := rfl

include hb hc in
@[reassoc] lemma lift_snd : lift a b hl hr ≫ snd .. = b :=
  returnLeg.hom_ext hb (by rw [Category.assoc, snd_path, ← Category.assoc]; exact gear.lift_snd (f := a ≫ returnLeg.path ..) (g := b ≫ returnLeg.path ..) hl hr) hc

end

lemma ext {R : CommAlgCat.{0} k} {x y : uGear p k σ A u v B l R}
    (h : (fst ..).app x = (fst ..).app y) (h' : (snd ..).app x = (snd ..).app y) : x = y := by
  have : ofPoint x = ofPoint y :=
    hom_ext (by rw [ofPoint_comp, ofPoint_comp, h]) (by rw [ofPoint_comp, ofPoint_comp, h'])
  simpa using congrArg (·.app (𝟙 R)) this

lemma fst_left :
    fst p k σ A u v B l ≫ returnLeg.path .. ≫ left .. =
      snd .. ≫ returnLeg.path .. ≫ left .. := by
  rw [fst_path_assoc, snd_path_assoc, gear.snd_left]

lemma fst_right :
    fst p k σ A u v B l ≫ returnLeg.path .. ≫ right .. ≫ right .. =
      snd .. ≫ returnLeg.path .. ≫ right .. ≫ right .. := by
  rw [fst_path_assoc, snd_path_assoc, gear.snd_right]

variable {R : CommAlgCat.{0} k}

lemma mk (x : uAtlas p k σ (A ++ (u ++ B)) l R)
    (y : uAtlas p k σ (A ++ (v ++ B)) l R)
    (hb : x.base = y.base) (hc : x.clutch = y.clutch)
    (hl : x.path.left = y.path.left) (hr : x.path.right.right = y.path.right.right) :
    ∃ z : uGear p k σ A u v B l R, (fst ..).app z = x ∧ (snd ..).app z = y := by
  let k := lift (ofPoint x) (ofPoint y)
    (by rw [ofPoint_comp, ofPoint_comp]; exact congrArg ofPoint hl)
    (by rw [ofPoint_comp, ofPoint_comp]; exact congrArg ofPoint hr)
  have h : k ≫ fst .. = ofPoint x := rfl
  have h' : k ≫ snd .. = ofPoint y := lift_snd _ _
    (by rw [ofPoint_comp, ofPoint_comp]; exact congrArg ofPoint hb)
    (by rw [ofPoint_comp, ofPoint_comp]; exact congrArg ofPoint hc) _ _
  refine ⟨k.app (𝟙 R), ?_, ?_⟩
  · erw [← Space.comp_app, h]; simp
  · erw [← Space.comp_app, h']; simp

section
open uAtlas isoJet
variable [Finite E] {m : ℕ∞} (h : Room (A ++ (u ++ B)) l m)
    (h' : Room (A ++ (v ++ B)) l m)
    (j : isoJet p k n E m R) (x : uGear p k σ A u v B l R)
    (e : (isoJet.src ..).app j = (base ..).app x)

set_option backward.isDefEq.respectTransparency.types false in
lemma both : ∃ z : uGear p k σ A u v B l R,
    (fst ..).app z = move h j ((fst ..).app x) e ∧
    (snd ..).app z = move h' j ((snd ..).app x) e := by
  have lft : ((fst ..).app x).path.left = ((snd ..).app x).path.left :=
    congrArg (·.app x) fst_left
  have rgt : ((fst ..).app x).path.right.right = ((snd ..).app x).path.right.right :=
    congrArg (·.app x) fst_right
  refine mk _ _ rfl ?_ ?_ ?_
  · have t : ((fst ..).app x).path.tgt = ((snd ..).app x).path.tgt :=
      congrArg (·.tgt) rgt
    simp only [clutch_move, exitJet, t]
    rfl
  · apply Path.ext
    intro i
    rw [Path.left_v, Path.left_v, path_move, path_move, transport_v, transport_v]
    exact carry_congr rfl (congrArg (·.v i) lft) _ _
  · apply Path.ext
    intro i
    simp only [Path.right_v, path_move, transport_v]
    exact carry_congr rfl (congrArg (·.v i) rgt) _ _

include e in
def half : uGear p k σ A u v B l R := (both h h' j x e).choose

lemma half_fst : (fst ..).app (half h h' j x e) = move h j ((fst ..).app x) e :=
  (both h h' j x e).choose_spec.1

lemma half_snd : (snd ..).app (half h h' j x e) = move h' j ((snd ..).app x) e :=
  (both h h' j x e).choose_spec.2

-- redeclare binders order
end

open uAtlas
variable (p k σ) [Finite E] {m : ℕ∞}
    (h : Room (A ++ (u ++ B)) l m)
    (h' : Room (A ++ (v ++ B)) l m)

set_option backward.isDefEq.respectTransparency.types false in
def action : (isoJet.gd p k n E m).Action (base p k σ A u v B l) where
  act := half h h'
  app_act a y e := (congrArg (·.base) (half_fst h h' a y e)).trans (base_move ..)
  act_map φ a y e := by
    apply ext
    · simp only [half_fst, Hom.naturality, map_move]
      rfl
    · simp only [half_snd, Hom.naturality, map_move]
      rfl
  act_id _ _ _ := ext
    ((half_fst ..).trans (move_refl ..))
    ((half_snd ..).trans (move_refl ..))
  act_comp a b y _ e := by
    apply ext
    · simp only [half_fst]
      exact move_follow _ _ _ e _ _ _ _
    · simp only [half_snd]
      exact move_follow _ _ ((snd ..).app y) e _ _ _ _

lemma equivariant_fst :
    (action p k σ h h').Equivariant (uAtlas.action p k σ h) (GD.refl _) (fst ..) :=
  ⟨fun _ => rfl, fun _ _ _ => half_fst ..⟩

lemma equivariant_snd :
    (action p k σ h h').Equivariant (uAtlas.action p k σ h') (GD.refl _) (snd ..) :=
  ⟨fun _ => rfl, fun _ _ _ => half_snd ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.uGear

module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAction
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotate
import OAI.NumberTheory.Langlands.LatticeModifications.AtlasStandard
import OAI.NumberTheory.Langlands.LatticeModifications.LatPerfect

/-! # Rotating actors -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {σ : E ≃ E} {u v : List (Step n E)} {l m s t : ℕ∞}
    {A B : CommAlgCat.{0} k}

namespace chain

set_option backward.isDefEq.respectTransparency.types false in
lemma path_ext {x y : chain p k (u++v) A} (l : x.left = y.left) (r : x.right = y.right) :
    x = y := by
  have h := x.append_left_right
  simp only [l,r,Path.append_left_right] at h
  exact h.symm

variable (g : ghostGauge p k n E A)

lemma ghost_left (x : chain p k (u++v) A) :
    ((ghostAc ..).act g x).left = (ghostAc ..).act g x.left := rfl

lemma ghost_right (x : chain p k (u++v) A) :
    ((ghostAc ..).act g x).right = (ghostAc ..).act g x.right := rfl

lemma F_ghost [Finite E] (x : chain p k u A) :
    (F p k 1 σ u).app ((ghostAc ..).act g x) =
      (ghostAc ..).act ((ghostGauge.F p k n 1 σ).app g) ((F p k 1 σ u).app x) :=
  ext fun _ => latSpace.F_gauge ..

end chain
namespace uAtlas

variable [Finite E] (h : Room v m l) (H : Room (u++v) l s)
    (H' : Room (v.map (Step.map σ) ++ u) m t) (r : Room v t s)

section
variable (g : ghostGauge p k n E A) {L : latSpace p k n E A}
    (x : uAtlas p k σ (u++v) l A) (e : (src ..).app (ofGauge s L g) = x.base)
    {b : ghostGauge p k n E A} {N : latSpace p k n E A}
    (hb : x.clutch = ofGauge l N b)
include hb

lemma turn_move_gauge :
    turn h (move H (ofGauge s L g) x e) = (chain.ghostAc ..).act g (turn h x) := by
  erw [turn_ofGauge h x hb, turn_ofGauge _ _ (clutch_move_ofGauge _ _ _ rfl hb),
    path_move_ofGauge _ _ _ rfl, chain.ghost_right, ← Gr.Ac.mul_act, ← Gr.Ac.mul_act]
  congr 1
  group

lemma rotate_move_gauge (e') :
    (rotate p k σ u v h).app (move H (ofGauge s L g) x e) =
    move H' (ofGauge t ((rotate p k σ u v h).app x).base g)
      ((rotate p k σ u v h).app x) e' := by
  have eb : ((rotate p k σ u v h).app (move H (ofGauge s L g) x e)).base =
      (latSpace.ghostAc ..).act g ((rotate p k σ u v h).app x).base := by
    rw [rotate_base,rotate_base,turn_move_gauge _ _ _ _ _ hb]; rfl
  apply returnLeg.ext
  · rw [eb,base_move,tgt_ofGauge]
  · rw [path_move_ofGauge _ _ _ rfl]
    apply chain.path_ext
    · rw [rotate_left,turn_move_gauge _ _ _ _ _ hb, chain.ghost_left,rotate_left,chain.F_ghost]
    · rw [rotate_right,path_move_ofGauge _ _ _ rfl,chain.ghost_left,chain.ghost_right,rotate_right]
  · rw [clutch_move_ofGauge _ _ _ rfl (rotate_clutch_ofGauge h x hb)]

    rw [rotate_clutch_ofGauge _ _ (clutch_move_ofGauge _ _ _ rfl hb),eb,tgt_ofGauge]
end

section
variable (j : isoJet p k n E s A) (x : uAtlas p k σ (u++v) l A)
    (e : (src ..).app j = x.base)
include r e

lemma can_tumble : CanShift t j ((rotate p k σ u v h).app x).base :=
  ⟨_,by rw [rotate_base,e,← turn_tgt h x]; exact (chain.near _).symm,r⟩

def tumble : isoJet p k n E t A := shift _ _ _ (can_tumble h r j x e)

lemma tumble_src :
    (src ..).app (tumble h r j x e) = ((rotate p k σ u v h).app x).base := src_shift ..

lemma map_tumble (φ : A ⟶ B) :
    (isoJet ..).map φ (tumble h r j x e) =
      tumble h r ((isoJet ..).map φ j) ((uAtlas ..).map φ x)
        (by rw [Hom.naturality, e]; rfl) := by
  simp only [tumble,map_shift,Hom.naturality,returnLeg.map_base]

lemma rotate_move (e') :
    (rotate p k σ u v h).app (move H j x e) =
    move H' (tumble h r j x e) ((rotate p k σ u v h).app x) e' := by
  refine ZariskiSep.eq_of_locEq (((locally_gauge j).and (locally_gauge x.clutch)).mono ?_)
  rintro B φ ⟨⟨L,g,hg⟩,⟨N,b,hb⟩⟩
  simp only [← Hom.naturality, map_move,map_tumble]
  simp only [tumble,← hg,shift_ofGauge]
  exact rotate_move_gauge _ _ _ _ ((uAtlas ..).map φ x) _ hb.symm _

end

lemma tumble_follow (j j' : isoJet p k n E s A) (x y : uAtlas p k σ (u++v) l A)
    (es e ej ej' et) :
    tumble h r (follow j j' es) x e =
      follow (tumble h r j x ej) (tumble h r j' y ej') et := by
  refine ZariskiSep.eq_of_locEq (((locally_gauge j).and (locally_gauge j')).mono ?_)
  rintro B φ ⟨⟨L,g,hg⟩,⟨N,b,hb⟩⟩
  simp only [map_tumble,map_follow]
  simp only [tumble,← hg,← hb,follow_ofGauge,shift_ofGauge]

variable (p k σ)

def tumbleArr : (action p k σ H).gd.arr ⟶ (action p k σ H').gd.arr where
  app a := ⟨(tumble h r a.val.1 a.val.2 a.property,(rotate p k σ u v h).app a.val.2),
    tumble_src h r _ _ a.property⟩
  naturality _ a := Subtype.ext (Prod.ext (map_tumble _ r _ _ a.property _).symm ((rotate ..).naturality ..))

def rotateMap : GD.Map (action p k σ H).gd (action p k σ H').gd (rotate p k σ u v h) where
  arr := tumbleArr p k σ h H H' r
  src _ := rfl
  tgt a := (rotate_move h H H' r _ _ a.property (tumble_src _ _ _ _ _)).symm
  comp a b e := Subtype.ext (Prod.ext (tumble_follow h r _ _ _ _ _
    ((action p k σ H).gd.comp a b e).property a.property b.property _) rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.uAtlas


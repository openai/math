module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

/-! # Yokes with a change of stamp -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG CategoryTheory

open Emission

variable {G H : Graph} {T C D : Type} [Category T] [Category C] [Category D]

/-- A partial match of readings as e.g. between synchronized and permanent
stamps. The match only has to apply at some vertices (spillover at
other vertices need not make sense). -/
structure Reel (X Y : Roll G T C) where
  ok : G.Obj → Prop
  live {x t} : ok x → X.live x t → Y.live x t
  iso {x t} : ok x → X.live x t → (X.obj x t ≅ Y.obj x t)
  map {x t u} (f : t ⟶ u) (h : ok x) (a b) :
    X.map x f ≫ (iso h b).hom = (iso h a).hom ≫ Y.map x f
  stroke {x y} (e : G.edge x y) (t i j a b) :
    X.stroke e t ≫ (iso j b).hom = (iso i a).hom ≫ Y.stroke e t

attribute [reassoc] Reel.map Reel.stroke

namespace Reel

variable {X X' : Roll G T C} {Y Y' : Roll H T C} {S : Signal G H}

def refl (X : Roll G T C) : Reel X X where
  ok _ := True
  live _ a := a
  iso _ _ := .refl _
  map := by intros; simp
  stroke := by intros; simp

def pre (r : Reel X X') (g : Graph.Map H G) :
    Reel (X.pre g) (X'.pre g) where
  ok x := r.ok (g.obj x)
  live := r.live
  iso := r.iso
  map := r.map
  stroke e := r.stroke (g.map e)

def post (r : Reel X X') (F : C ⥤ D) :
    Reel (X.post F) (X'.post F) where
  ok := r.ok
  live := r.live
  iso i a := F.mapIso (r.iso i a)
  map f i a b := by
    simpa only [Functor.map_comp] using! congrArg F.map (r.map f i a b)
  stroke e t i j a b := by
    simpa only [Functor.map_comp] using! congrArg F.map (r.stroke e t i j a b)

@[reassoc]
theorem pin (r : Reel Y Y') {x y} (e : G.edge x y) (p : S.paths e)
    (t i a) :
    S.pin Y e p t ≫ (r.iso i a).hom = (r.iso i a).hom ≫ S.pin Y' e p t := by
  unfold Signal.pin
  cases S.den e p with
  | none => simp
  | some d => exact r.stroke d t i i a a

/-- Conjugate a yoke through partial readings. -/
def yoke (r : Reel X X') (s : Reel Y Y')
    (i : ∀ x, r.ok x) (j : ∀ x, s.ok (S.v x)) (w : S.Yoke X' Y') :
    S.Yoke X Y where
  iso x t a b := r.iso (i x) a ≪≫ w.iso x t (r.live (i x) a) (s.live (j x) b) ≪≫
    (s.iso (j x) b).symm
  natural x _ _ f a b c d := by
    rw [← cancel_mono (s.iso (j x) d).hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [Iso.inv_hom_id, Category.comp_id, r.map_assoc f _ a,
      w.natural x f (r.live (i x) a) (s.live (j x) b),
      s.map f _ b, Iso.inv_hom_id_assoc]
  isIso {x y} e p t a b c d := by
    have := w.isIso e p t (r.live (i x) a) (s.live (j x) b)
      (r.live (i y) c) (s.live (j y) d)
    rw [← Category.comp_id (S.pin Y e p t), ← (s.iso (j x) b).hom_inv_id,
      pin_assoc]
    infer_instance
  commute {x y} e p t a b c d := by
    rw [← cancel_mono (s.iso (j y) d).hom]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
    rw [Iso.inv_hom_id, Category.comp_id, pin_assoc, r.stroke_assoc e t (i x) _ a,
      Iso.inv_hom_id_assoc, w.commute, s.stroke _ t (j x) _ b]

end Reel

variable (f : Graph.Map G H)

abbrev straight : Signal G H where
  v := f.obj
  paths _ := Unit
  den _ _ := none
  num e _ := f.map e

theorem straight_full : (straight f).Full := fun _ => ⟨()⟩

def straight_carry {X : G.Rep C} {Y : H.Rep C} (i : X ≅ Y.pre f) :
    (straight f).Carry X Y where
  iso := Graph.Rep.isoAt i
  isIso _ _ := inferInstanceAs (IsIso (𝟙 _))
  commute {x _} _ _ := by
    rw [← cancel_epi (Graph.Rep.isoAt i x).hom]
    change _ ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp, Iso.hom_inv_id_assoc]
    exact i.hom.naturality _

def straight_yoke (Y : Roll H T C) :
    (straight f).Yoke (Y.pre f) Y where
  iso _ _ _ _ := Iso.refl _
  natural _ _ _ _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  isIso _ _ _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 _))
  commute _ _ _ _ _ _ _ := by
    change 𝟙 _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas

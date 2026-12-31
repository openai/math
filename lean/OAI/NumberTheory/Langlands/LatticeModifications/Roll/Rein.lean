module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Cable

/-! # From cables to representations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Roll
open CategoryTheory DG Filter

variable {G H : Graph}
variable {A C T : Type} [SmallCategory A] [SmallCategory C] [SmallCategory T]

variable {D : Type} [SmallCategory D]
variable {R : Roll G T A} {S : Roll H T A} {r : G.Rep C}

section

variable {F : A ⥤ D} {V : C ⥤ T ⥤ D} (b : (R.post F).Frame (r.post V))

/-- Evaluate the frame at one point to obtain comparison data. -/
def Frame.flash (t : T) : R.Flash r t where
  D := D
  F := F
  V := V ⋙ (evaluation T D).obj t
  iso x := (b.vertex x).iso t
  natural e := b.naturality e t

lemma Tuned.test {x y : G.Obj} {a : R.Cable x y} {f} (h : Tuned r a f)
    (t : T) (hx : R.live x t) (hy : R.live y t) :
    (V.map f).app t ≫ ((b.vertex y).iso t hy).hom =
      ((b.vertex x).iso t hx).hom ≫ F.map (a t hx hy) :=
  h (b.flash t) hx hy

end

/-- The rolls are matched on vertices, naturally in the test coordinate. -/
structure Rein (S : Roll H T A) (R : Roll G T A) (v : H.Obj → G.Obj) where
  live {x t} : S.live x t ↔ R.live (v x) t
  iso (x t) : S.live x t → (S.obj x t ≅ R.obj (v x) t)
  natural (x) {t u} (f : t ⟶ u) (ht hu) :
    S.map x f ≫ (iso x u hu).hom = (iso x t ht).hom ≫ R.map (v x) f

namespace Rein

variable {v : H.Obj → G.Obj} (w : Rein S R v)

def cable {x y : H.Obj} (e : H.edge x y) : R.Cable (v x) (v y) :=
  fun t hx hy => (w.iso x t (w.live.mpr hx)).inv ≫
    S.stroke e t ≫ (w.iso y t (w.live.mpr hy)).hom

/-- The strokes are transported as well. -/
structure Ride (r : G.Rep C) where
  map {x y} : H.edge x y → (r.obj (v x) ⟶ r.obj (v y))
  tuned {x y} (e : H.edge x y) : Tuned r (w.cable e) (map e)

namespace Ride

variable {w} (p : w.Ride r)

@[instance_reducible]
def rep : H.Rep C where
  obj x := r.obj (v x)
  map e := p.map e

variable {F : A ⥤ D} {V : C ⥤ T ⥤ D}

lemma step {x₁ y₁ : D} {x₂ y₂ x₃ y₃ : A}
    {a : x₁ ⟶ y₁} {c : x₃ ⟶ y₃}
    (b : x₂ ⟶ y₂) (i : x₁ ≅ F.obj x₂) (j : y₁ ≅ F.obj y₂)
    (s : x₃ ≅ x₂) (t : y₃ ≅ y₂)
    (h : a ≫ j.hom = i.hom ≫ F.map b) (k : c ≫ t.hom = s.hom ≫ b) :
    a ≫ (j ≪≫ (F.mapIso t).symm).hom = (i ≪≫ (F.mapIso s).symm).hom ≫ F.map c := by
  have : b ≫ t.inv = s.inv ≫ c := by
    rw [← cancel_epi s.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← k]
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← F.map_comp,
    ← F.map_comp, this]

/-- Pass to the transported representation keeping the display functors `F,V`. -/
def frame (b : (R.post F).Frame (r.post V)) :
    (S.post F).Frame (p.rep.post V) where
  vertex x :=
    { iso := fun t ht => (b.vertex (v x)).iso t (w.live.mp ht) ≪≫
        (F.mapIso (w.iso x t ht)).symm
      naturality := fun {t u} f ht hu =>
        step (R.map (v x) f) _ _ _ _
          ((b.vertex (v x)).naturality f (w.live.mp ht) (w.live.mp hu))
          (w.natural x f ht hu) }
  naturality e t hx hy :=
    step (w.cable e t (w.live.mp hx) (w.live.mp hy)) _ _ _ _
      ((p.tuned e).test b t (w.live.mp hx) (w.live.mp hy))
      (by simp [cable])

end Ride
end Rein

end OAI.NumberTheory.Langlands.LatticeModifications.Roll

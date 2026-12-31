module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Rein.Peg

/-!
# Itinerary

Pin the functor on vertices. It then respects joins by tuning.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Roll.Rein
open CategoryTheory DG Filter

variable {G H : Graph}
variable {A C D T : Type} [SmallCategory A] [SmallCategory C] [SmallCategory D] [SmallCategory T]
variable {S : Roll G T A} {R : Roll H T A}
variable {v : G.Obj → H.Obj}

structure Route (w : Rein S R v) (s : G.Rep D) (r : H.Rep C) (l : Filter T) (F : D ⥤ C) where
  crisp : R.Crisp r l
  ride : w.Ride r
  onGen : s.post F ≅ ride.rep

variable {s : G.Rep D} {r : H.Rep C} {w : Rein S R v}
variable {l : Filter T} {F : D ⥤ C} {x y : G.Obj}

namespace Route
variable (h : w.Route s r l F)

def app (x : G.Obj) : F.obj (s.obj x) ≅ r.obj (v x) := Graph.Rep.isoAt h.onGen x

def Carries (f : s.obj x ⟶ s.obj y) (g : r.obj (v x) ⟶ r.obj (v y)) :=
  F.map f ≫ (h.app y).hom = (h.app x).hom ≫ g

lemma onEdge (e : G.edge x y) : h.Carries (s.map e) (h.ride.map e) :=
  h.onGen.hom.naturality e

lemma carries_tuned {e : G.edge x y} {f} (p : Tuned r (w.cable e) f) :
    h.Carries (s.map e) f := by
  rw [p.unique (h.ride.tuned e) h.crisp]
  exact h.onEdge e

lemma carries_ratio
    {q : G.edge x x} {p : G.edge x y}
    {q' : H.edge (v x) (v x)} {p' : H.edge (v x) (v y)}
    [IsIso (s.map q)] [IsIso (r.map q')]
    {f f'} (hf : s.map q ≫ f = s.map p) (hf' : r.map q' ≫ f' = r.map p')
    (agree : ∀ᶠ t in l, w.Concord q p q' p' t) :
    h.Carries f f' := by
  unfold Carries
  have m := h.onEdge q
  have n := h.onEdge p
  unfold Carries at m n
  have : IsIso (h.ride.map q) := by
    rw [← (h.app x).inv_hom_id_assoc (h.ride.map q), ← m]
    infer_instance
  rw [← cancel_epi (h.app x).inv, Iso.inv_hom_id_assoc]
  apply h.ride.ratio_eq h.crisp agree _ hf'
  rw [← cancel_epi (h.app x).hom, ← Category.assoc, ← m, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← F.map_comp, hf]
  exact n

end Route
end OAI.NumberTheory.Langlands.LatticeModifications.Roll.Rein

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Vertex

/-!
# Matrices and changes of frame, for a wall shape

For definition of the action groupoid over the total base, we separate
the edge compatibility (which depends on tags and thus the parameter point)
from the data. Coordinate pairs are in an ambient group `Changes`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open Profile

variable {R : Roster} (S : Shape R)

abbrev Matrices (A : Type) [CommRing A] :=
  (i : R.I) → (S.profile i).VertexData A

abbrev Changes (A : Type) [CommRing A] :=
  (i : R.I) →
    ((j : (S.profile i).Panel) →
      Gauge ((S.profile i).size j) ((S.profile i).Factors j) A ×
      Gauge ((S.profile i).size j) ((S.profile i).Factors j) A) ×
    Gauge R.n R.E A

variable {S} {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace Matrices

def map (f : A →+* B) : S.Matrices A →* S.Matrices B where
  toFun a i := VertexData.map f (a i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

@[simp] lemma map_id (a : S.Matrices A) : map (.id _) a = a := rfl

lemma map_comp (f : A →+* B) (g : B →+* C) (a : S.Matrices A) :
    map (g.comp f) a = map g (map f a) := rfl

end Matrices

namespace Changes

def map (f : A →+* B) : S.Changes A →* S.Changes B where
  toFun a i := (fun j => (Gauge.map f ((a i).1 j).1, Gauge.map f ((a i).1 j).2),
                Gauge.map f (a i).2)
  map_one' := funext fun _ => Prod.ext (funext fun _ => Prod.ext (map_one (Gauge.map f))
    (map_one (Gauge.map f))) (map_one (Gauge.map f))
  map_mul' a b := funext fun i => Prod.ext (funext fun j => Prod.ext
    (map_mul (Gauge.map f) ((a i).1 j).1 ((b i).1 j).1)
    (map_mul (Gauge.map f) ((a i).1 j).2 ((b i).1 j).2))
    (map_mul (Gauge.map f) (a i).2 (b i).2)

@[simp] lemma map_id (a : S.Changes A) : map (.id _) a = a := rfl

lemma map_comp (f : A →+* B) (g : B →+* C) (a : S.Changes A) :
    map (g.comp f) a = map g (map f a) := rfl

/-- Divided edge compatibility. -/
def Fit (t : S.Panel → A) (a : S.Changes A) : Prop :=
  ∀ i j, (a i).1 j ∈ ((S.profile i).step j).edge (t ⟨i,j⟩)

lemma fit_one (t : S.Panel → A) : Fit t 1 :=
  fun _ _ => Subgroup.one_mem _

namespace Fit

variable {t : S.Panel → A} {a b : S.Changes A}

lemma mul (h : Fit t a) (k : Fit t b) : Fit t (a*b) :=
  fun i j => Subgroup.mul_mem _ (h i j) (k i j)

lemma inv (h : Fit t a) : Fit t (a⁻¹) :=
  fun i j => Subgroup.inv_mem _ (h i j)


def actor (h : Fit t a) (i) : (S.profile i).Actors (fun j => t ⟨i,j⟩) :=
  (fun j => ⟨_, h i j⟩, (a i).2)

lemma map (h : Fit t a) (f : A →+* B) {u : S.Panel → B}
    (e : ∀ i, f (t i) = u i) : Fit u (Changes.map f a) :=
  fun i j => (Step.Edge.map f (e _) ((h.actor i).edge j)).property

variable (F : Gauge R.n R.E A →* Gauge R.n R.E A)

def act (h : Fit t a) (x : S.Matrices A) : S.Matrices A :=
  fun i => (h.actor i).act F (x i)

lemma act_one (t : S.Panel → A) (x) : (fit_one t).act F x = x :=
  funext fun _ => Actors.act_one (t := fun j => t ⟨_,j⟩) F _

lemma act_mul (h : Fit t a) (k : Fit t b) (x) :
    (h.mul k).act F x = h.act F (k.act F x) :=
  funext fun i => Actors.act_mul F (h.actor i) (k.actor i) _

lemma map_act (h : Fit t a) (x) (f : A →+* B) {u : S.Panel → B}
    (e : ∀ i, f (t i) = u i)
    (F' : Gauge R.n R.E B →* Gauge R.n R.E B)
    (hF : ∀ g, Gauge.map f (F g) = F' (Gauge.map f g)) :
    Matrices.map f (h.act F x) = (h.map f e).act F' (Matrices.map f x) :=
  funext fun i => Actors.map_act F f (fun _ => e _) F' hF (h.actor i) (x i)

end Fit
end Changes

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

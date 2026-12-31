module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Two movement spans

We handle inclinations collectively with lenses by factoring both
operations through a common pair of functors and packet links. Here
we only keep track of the *direct* comparisons along matched packets.
Fractions and shadow packets are in the next layer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}

/-- Direct comparison data for two Era lots. -/
structure Bight (x : Lot K I) (y : Lot K J) where
  g : J → I
  H : Heart
  L : AF (bowl x.U x.v.lamp).C H.C
  R : AF (bowl y.U y.v.lamp).C H.C
  spots (a : Batch x.M.N) (b : Batch y.M.N) :
    IsoA (L (meal x.U x.v.lamp a)) (R (meal y.U y.v.lamp b)) → Prop

namespace Bight

abbrev Spot (B : Bight x y) (a b) :=
  IsoA (B.L (meal x.U x.v.lamp a)) (B.R (meal y.U y.v.lamp b))

def Pass (B : Bight x y) (wide : Qty → Prop) (r : Recipe x.U x.v.lamp Z)
    (r' : Recipe y.U y.v.lamp Z) :=
  ∀ {a b q w d c i}, wide q → Swell x.M x.hedge.st q a w d c → B.spots a b i →
    ∀ z, Paints B.L B.R i (r.k q a z) (r'.k q b z)

open Projector

variable {b : x.U.Branch y.U} {P : Projector x y b}

@[instance_reducible]
def lens (h : P.Plugged) : Bight x y where
  g := b.base
  H := Flash.combined b y.H
  L := h.flash.left
  R := Flash.right b y.H
  spots a a' i :=
    ∃ (u : P.Band) (s : Strip u a a') (ha : Holds x a), i = (s.place h).total ha

theorem lens_pass (h : P.Plugged) (wide) (r : Recipe x.U x.v.lamp Z) (r') :
    (lens h).Pass wide r r' ↔ Cross h wide r r' := by
  constructor
  · intro e u a b q w d c s h v ha
    exact e h v ⟨u,s,ha,rfl⟩
  · rintro e a b q w d c i h v ⟨_,s,ha,rfl⟩
    exact e s h v ha

variable {S : Theme I}
variable (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
variable (G : Face) (n : S.Records)

/-- The inclination direct link, literally the climbed batch. -/
inductive HighStep (a : Batch (x.machine m).N) :
    (b : Batch (x.machine n).N) →
    IsoA (meal U (x.lamp m) a) (meal U (x.lamp n) b) → Prop where
  | climb (h : climbs x m n U a) : HighStep a a (climb h)

@[instance_reducible]
def rise : Bight (x.harbor U F m) (x.harbor U G n) where
  g := id
  H := bowl U (x.lamp m)
  L := .id _
  R := .id _
  spots := HighStep x U m n

omit [Serre.Available] in
lemma paints_id {C : Ac} [Abel C] {A B : C} (i : IsoA A B) (s t) :
    Paints (.id C) (.id C) i s t ↔ i.hom.push s = t := by
  rw [Paints, AF.id_sub, AF.id_sub]

theorem rise_pass (wide) (r : Recipe U (x.lamp m) Z) (r') :
    (rise x U F m G n).Pass wide r r' ↔ RiseCross x F m n wide r r' := by
  constructor
  · intro e q a w d c h v k z
    exact (paints_id ..).mp (e h v (.climb k) z)
  · rintro e a _ q w d c _ h v ⟨k⟩ z
    exact (paints_id ..).mpr (e h v k z)

end Bight

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

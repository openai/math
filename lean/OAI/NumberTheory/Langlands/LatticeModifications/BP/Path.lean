module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Batch
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.CheckAcrossSample.CashierSample

/-!
# Bare-paid route

Route from a (usually horizontal) bare station to a family of endpoints,
carrying auxiliary paid (XP) offices. Its legs don't impose *morphism*
preservation in XP except at compatibility checkouts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open CategoryTheory DG Lab
open Venue (mix)
open Catalog (family)

variable {ι κ : Type} {L : Lab ι}

/-- Auxiliary office. `twins` will pair objects differing by a yaw shift. -/
structure Gadget (A : Scene L) (M : Lab κ) where
  V : Venue M
  g : A.seed.Rep V.C.Obj
  twins : V.C.Obj → V.C.Obj → Prop

variable {M : Lab κ} (m : Seal.Mode) (p : Route ι κ)
  {A B : Scene L} (X : Gadget A M) (Y : Gadget B M)

structure Valid : Prop where
  ready : A.Ready
  staffed : (A.sec m).Staffed
  license : X.V.License L p
  sold : A.SoldAt m X.V p X.g 1

def Related (x y : X.V.C.Obj) : Prop :=
  ∃ x' y', X.twins x' y' ∧ Nonempty (x ≅ x') ∧ Nonempty (y ≅ y')


def Shows {V W : Venue M} (G : V.C ⟶ W.C) (r : ℝ) :=
  ∀ ⦃z⦄, z ∈ M.tube → G.Shows (V.P.price z) (W.P.price z) r

/-- Both legs, two scales may differ. -/
structure Escort (f : (A.sec m).C ⟶ (B.sec m).C)
    (F : X.V.C ⟶ Y.V.C) (r : ℝ) : Prop where
  left : Valid m p X
  right : Valid m p Y
  run : A.Runs m (B.sec m).P.price r f
  showF : ∃ s, Shows F s
  check : A.CheckAcross m X.g B m Y.g f F

def Carries (F : X.V.C ⟶ Y.V.C) :=
  ∀ x x', X.twins x x' → Related Y (F.obj x) (F.obj x')

/-- Finite zigzag of routes. Scale is bare scale. -/
inductive Fly : {A B : Scene L} → Gadget A M → Gadget B M →
    ((A.sec m).C ⟶ (B.sec m).C) → ℝ → Prop where
| nil {A : Scene L} {X : Gadget A M} :
    Valid m p X → Fly X X (𝟙 _) 1
| forth {A B : Scene L} {X : Gadget A M} {Y : Gadget B M} {f F r} :
    Escort m p X Y f F r → Carries X Y F → Fly X Y f r
| back {A B : Scene L} {X : Gadget A M} {Y : Gadget B M}
    {f : (A.sec m).C ⟶ (B.sec m).C} {F : X.V.C ⟶ Y.V.C} {r} [IsIso f] [IsIso F] :
    Escort m p X Y f F r → Carries Y X (inv F) → Fly Y X (inv f) r⁻¹
| trans {A B C : Scene L} {X : Gadget A M} {Y : Gadget B M} {Z : Gadget C M}
    {f g r s} :
    Fly X Y f r → Fly Y Z g s → Fly X Z (f ≫ g) (r * s)

variable {I : Type} (U : UFrame I) {C : I → Scene L}
  (Z : ∀ i, Gadget (C i) M)

/-- Represented by related pairs in the components. -/
def Paired :=
  let k := (family U (fun i => (Z i).V)).bup
  fun x y : k.cat.Obj =>
    ∃ x' y' : k.pre.Obj,
      Nonempty (k.q.obj x' ≅ x) ∧ Nonempty (k.q.obj y' ≅ y) ∧
      ∀ᶠ i in U.f, Related (Z i) (x'.1 i) (y'.1 i)

structure Takes
    (g : (B.sec m).C ⟶ (mix U (fun i => (C i).sec m)).C)
    (G : Y.V.C ⟶ (mix U (fun i => (Z i).V)).C) (r : ℝ) : Prop where
  left : Valid m p Y
  right : Scene.Batch U C m (fun i => (Z i).V) p (fun i => (Z i).g)
  run : B.Runs m (mix U (fun i => (C i).sec m)).P.price r g
  showG : ∃ s, Shows G s
  check : B.CheckAcrossSample m Y.g U C m (fun i => (Z i).V) (fun i => (Z i).g) g G
  carries : ∀ y y', Y.twins y y' → Paired U Z (G.obj y) (G.obj y')

def Trip (h : (A.sec m).C ⟶ (mix U (fun i => (C i).sec m)).C) (r : ℝ) :=
  ∃ (B : Scene L) (Y : Gadget B M), ∃ f g G a b,
    Fly m p X Y f a ∧ Takes m p Y U Z g G b ∧ f ≫ g = h ∧ a * b = r

end OAI.NumberTheory.Langlands.LatticeModifications.BP

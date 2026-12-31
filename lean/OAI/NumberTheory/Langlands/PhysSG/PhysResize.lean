module

public import OAI.NumberTheory.Langlands.PhysSG
public import OAI.NumberTheory.Langlands.RateRebase

/-!
# Change of units on physical registers

`resize c` allows interpretation after multiplication of geometric rates
by `c`, by replacing each register at repetition rate `w` by the one
at rate `w / c`. Both objects and mapping of arrows at a slot agree
definitionally with that slot at `w / c`. The functor also sends
products to products strictly; its tensorator and unit comparison
are identities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.PhysSG

open scoped SG
open Lab

def Term.resize (c : PosReal) : Term → Term
  | .unit => .unit
  | .prod x y => .prod (x.resize c) (y.resize c)
  | .place w A => .place (w / c) A

variable (c : PosReal)

/-- New syntactic object after change of units. -/
def resizeObj (x : PhysSG) : PhysSG := Term.resize c x

/-- Comparison under evaluation. -/
def adjust {K} (R : RateAtlas K) :
    (x : PhysSG) → Gate (obj R (resizeObj c x)) (obj (R.rebase c) x)
  | Term.unit => Gate.refl _
  | Term.prod x y => (adjust R x).prod (adjust R y)
  | Term.place _ _ => Gate.refl _

/-- Rebase arrows by conjugation with `adjust`. -/
def resizeMap {x y : PhysSG} (f : GA x y) : GA (resizeObj c x) (resizeObj c y) :=
  fun _ R => (adjust c R x).trans ((map (R.rebase c) f).trans (adjust c R y).symm)

lemma adjust_resizeMap {x y : PhysSG} (f : GA x y) {K} (R : RateAtlas K) z :
    adjust c R y (map R (resizeMap c f) z) = map (R.rebase c) f (adjust c R x z) :=
  (adjust c R y).apply_symm_apply _

lemma resizeMap_eq {x y : PhysSG} {f : GA x y} {g : GA (resizeObj c x) (resizeObj c y)}
    (h : ∀ {K} (R : RateAtlas K) z,
      map (R.rebase c) f (adjust c R x z) = adjust c R y (map R g z)) :
    resizeMap c f = g :=
  ext fun R => Gate.ext fun z => (adjust c R y).injective ((adjust_resizeMap c f R z).trans (h R z))

lemma resizeMap_seq {x y z : PhysSG} (f : GA x y) (g : GA y z) :
    resizeMap c (f ≫₉ g) = resizeMap c f ≫₉ resizeMap c g := by
  apply resizeMap_eq
  intro K R t
  change map (R.rebase c) g (map (R.rebase c) f _) =
    adjust c R z (map R (resizeMap c g) (map R (resizeMap c f) _))
  rw [adjust_resizeMap, adjust_resizeMap]

lemma resizeMap_tensor {x x' y y' : PhysSG} (f : GA x x') (g : GA y y') :
    resizeMap c (f ⊗₉ g) = resizeMap c f ⊗₉ resizeMap c g := rfl

lemma resizeMap_assoc (x y z : PhysSG) : resizeMap c (.assoc x y z) =
    GA.assoc (resizeObj c x) (resizeObj c y) (resizeObj c z) :=
  resizeMap_eq c (fun _ _ => rfl)

lemma resizeMap_braid (x y : PhysSG) : resizeMap c (.braid x y) =
    GA.braid (resizeObj c x) (resizeObj c y) :=
  resizeMap_eq c (fun _ _ => rfl)

lemma resizeMap_lUnit (x : PhysSG) : resizeMap c (.lUnit x) = GA.lUnit (resizeObj c x) :=
  resizeMap_eq c (fun _ _ => rfl)

lemma resizeMap_rUnit (x : PhysSG) : resizeMap c (.rUnit x) = GA.rUnit (resizeObj c x) :=
  resizeMap_eq c (fun _ _ => rfl)

/-- Change of units. -/
def resize : SGFun PhysSG PhysSG where
  obj := resizeObj c
  map := resizeMap c
  map_id _ := resizeMap_eq c (fun _ _ => rfl)
  map_seq := resizeMap_seq c
  mul x y := GA.id (resizeObj c x ⋄₉ resizeObj c y)
  unit := GA.id PhysSG.one
  mul_nat _ _ := rfl
  assoc := resizeMap_assoc c
  braid := resizeMap_braid c
  lunit := resizeMap_lUnit c
  runit := resizeMap_rUnit c

lemma Controlled.resize {x y : PhysSG} {f : GA (x ⋄₉ y) (x ⋄₉ y)} (h : Controlled f) :
    Controlled (x := resize c x) (y := resize c y) ((resize c).map f) := by
  intro K R a b
  apply (adjust c R x).injective
  have h₁ := congrArg Prod.fst (adjust_resizeMap c f R (a,b))
  exact h₁.trans (h (R.rebase c) (adjust c R x a) (adjust c R y b))

lemma resize_slot (w : PosReal) (A) : resize c (slot w A) = slot (w / c) A := rfl

lemma resize_slot_map (w : PosReal) {A B} (f : GA A B) :
    (resize c).map ((slot w).map f) = (slot (w / c)).map f := rfl

lemma resize_slot_mul (w : PosReal) (A B) :
    (resize c).map ((slot w).mul A B) = (slot (w / c)).mul A B := rfl

lemma resize_slot_unit (w : PosReal) :
    (resize c).map ((slot w).unit) = (slot (w / c)).unit := rfl

lemma resize_join {a b w : PosReal} (h : a + b = w) (A) :
    (resize c).map (join h A) = join (RateAtlas.addRebase h c) A := rfl

end OAI.NumberTheory.Langlands.PhysSG

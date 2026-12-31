module

public import OAI.NumberTheory.Langlands.RateAtlas
public import OAI.NumberTheory.Langlands.Groupoid

/-!
# The groupoid of physical registers

Paper 1: syntactic registers indexed by finite tensor products of finite
alphabets, each factor at a specified rate (`PhysSG`). This form lets us
state persistence independently of the giant label kit used to construct
the physical measurement system.

For arrows we use **all** families of gates, indexed by an interpretation
of the rates in a kit via a rate atlas. In particular this supplies gate
application to each factor, product identifications (`slot`), and
regrouping at a sum of two rates (`join`). These are likely the only
generators needed (besides symmetric monoidal operations), but working
with all families avoids a presentation.

`PhysSG.slot w` is a symmetric monoidal functor from finite labels into this
groupoid. `PhysSG.eval R` evaluates by the rate atlas `R`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab

namespace PhysSG

/-- Syntax for repeated measurements. -/
inductive Term where
  | unit
  | prod (x y : Term)
  | place (w : PosReal) (A : Lab finiteKit)

def Term.eval {K} (R : RateAtlas K) : Term → Lab K
  | .unit => K.unit
  | .prod x y => (x.eval R).prod (y.eval R)
  | .place w A => R w A

/-- Arrows, parameterized by an interpretation. -/
def Arr (x y : Term) : Type _ :=
  ∀ K (R : RateAtlas K), Gate (x.eval R) (y.eval R)

end PhysSG

open PhysSG

/-- Groupoid indexing physical registers (independent of a choice
of concrete rate atlas). -/
def PhysSG : SG where
  Carrier := Term
  Hom := Arr
  id _ _ _ := Gate.refl _
  seq f g K R := (f K R).trans (g K R)
  inv f K R := (f K R).symm
  id_seq _ := rfl
  seq_id _ := rfl
  seq_assoc _ _ _ := rfl
  seq_inv f := by
    funext K R
    exact Gate.ext fun x => (f K R).symm_apply_apply x
  inv_seq f := by
    funext K R
    exact Gate.ext fun x => (f K R).apply_symm_apply x
  unit := .unit
  mul := .prod
  tensor f g K R := (f K R).prod (g K R)
  tensor_id _ _ := rfl
  tensor_seq _ _ _ _ := rfl
  assoc x y z _ R := Gate.assoc (x.eval R) (y.eval R) (z.eval R)
  braid x y _ R := Gate.swap (x.eval R) (y.eval R)
  lUnit x _ R := Gate.unitProd (x.eval R)
  rUnit x _ R := Gate.prodUnit (x.eval R)
  assoc_nat _ _ _ := rfl
  braid_nat _ _ := rfl
  lUnit_nat _ := rfl
  rUnit_nat _ := rfl
  pentagon _ _ _ _ := rfl
  symmetry _ _ := rfl
  hexagon _ _ _ := rfl
  triangle _ _ := rfl

namespace PhysSG

open scoped SG

variable {K : LabelKit}

/-- Interpretation of physical registers in a concrete atlas. -/
def eval (R : RateAtlas K) : SGFun PhysSG K.groupoid where
  obj := Term.eval R
  map f := f K R
  mul _ _ := Gate.refl _
  unit := Gate.refl _
  map_id _ := rfl
  map_seq _ _ := rfl
  mul_nat _ _ := rfl
  assoc _ _ _ := rfl
  braid _ _ := rfl
  lunit _ := rfl
  runit _ := rfl

/-- As a label, rather than a groupoid object. -/
def obj (R : RateAtlas K) (x : PhysSG) : Lab K := eval R x

/-- As a gate. -/
def map (R : RateAtlas K) {x y : PhysSG} (f : GA x y) : Gate (obj R x) (obj R y) :=
  (eval R).map f

lemma ext {x y : PhysSG} {f g : GA x y} (h : ∀ {K} (R : RateAtlas K), map R f = map R g) :
    f = g := by
  funext K R
  exact h R

/-- Gate controlled by the first label, in every interpretation. -/
def Controlled {x y : PhysSG} (f : GA (x ⋄₉ y) (x ⋄₉ y)) : Prop :=
  ∀ {K} (R : RateAtlas K) (a : obj R x) (b : obj R y), (map R f (a,b)).1 = a

/-- Single-factor registers at a fixed rate. -/
def slot (w : PosReal) : SGFun finiteKit.groupoid PhysSG where
  obj := Term.place w
  map f _ R := (R w).gate f
  mul A B _ R := (R w).mul A B
  unit _ R := (R w).unit
  map_id A := by
    funext K R
    exact (R w).gate_refl A
  map_seq f g := by
    funext K R
    exact (R w).gate_trans f g
  mul_nat f g := by
    funext K R
    exact (R w).mul_nat f g
  assoc A B C := by
    funext K R
    exact (R w).assoc A B C
  braid A B := by
    funext K R
    exact (R w).swap A B
  lunit A := by
    funext K R
    exact (R w).unitProd A
  runit A := by
    funext K R
    exact (R w).prodUnit A

/-- Regrouping at a sum of rates. -/
def join {a b w : PosReal} (h : a + b = w) (A : Lab finiteKit) :
    GA (slot a A ⋄₉ slot b A) (slot w A) := fun _ R => R.join h A

@[elab_as_elim]
lemma induction {motive : PhysSG → Prop} (x : PhysSG) (one : motive PhysSG.one)
    (prod : ∀ x y, motive x → motive y → motive (x ⋄₉ y))
    (slot : ∀ w (A : Lab finiteKit), motive (slot w A)) : motive x :=
  Term.rec (motive := motive) one prod slot x

lemma controlled_slot (w : PosReal) {A B : Lab finiteKit} (f : Gate (A.prod B) (A.prod B))
    (h : ∀ a b, (f (a,b)).1 = a) :
    Controlled ((slot w).mul A B ≫₉ (slot w).map f ≫₉ ((slot w).mul A B).inv) := by
  intro K R a b
  change (((R w).mul A B).symm ((R w).gate f ((R w).mul A B (a, b)))).1 = a
  exact (R w).read_ext fun i => by simp [h]

end PhysSG

end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube

/-!
# Recipe readers

We read earnings on the whole palette, or with a static spectator.
A yaw-position function specifies the fee to earn (zero in bare mode).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply

variable {I : Type} {M : Machine I}

/-- Orientation as in Freight: active slot first if `true`. -/
inductive Watch (M : Machine I)
  | full
  | pair (d : Bool) (y : Qty) (a : Batch M.N)

namespace Watch

def width : Watch M → Qty → Qty
  | .full, x => x
  | .pair true y _, x => x + y
  | .pair false y _, x => y + x

def box : Watch M → Batch M.N → Batch M.N
  | .full, b => b
  | .pair d _ a, b => Cache.Freight.joint d a b

def tape {b b'} : (k : Watch M) → Tape M b b' → Tape M (k.box b) (k.box b')
  | .full, f => f
  | .pair d _ a, f => Cache.Freight.dyn d a f

end Watch

variable [Serre.Available.{0}] {U : UFrame I} {Z : Type} [GeneralizedBooleanAlgebra Z]

@[instance_reducible]
def Wage.reader (v : Viewer M) (w : Wage U v.lamp Z) (z : Z)
    (k : Watch M) {D : Type} (fee : D → ℚ) : Reader M D where
  heart := bowl U v.lamp
  obj p := w.earns z (k.width p.tag.width) (fee p.tag.yaw) (k.box p.box)
  map _ _ f := w.map z _ _ _ _ (k.tape (f.tape v.mask))

@[instance_reducible]
def Recipe.reader (v : Viewer M) (r : Recipe U v.lamp Z) (z : Z)
    (k : Watch M) : Reader M Idle where
  heart := bowl U v.lamp
  obj p := (r.total z (k.width p.tag.width) (k.box p.box)).obj
  map _ _ f := act (r.total z _ _).β (r.total z _ _).β (mealMap U v.lamp (k.tape (f.tape v.mask)))

theorem Recipe.reader_eq (v : Viewer M) (r : Recipe U v.lamp Z) (wide) (z : Z)
    (k : Watch M) :
    r.reader v z k = (r.wage wide).reader v z k (fun _ => 0) := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

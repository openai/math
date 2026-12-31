module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flight
public import OAI.NumberTheory.Langlands.LatticeModifications.Delta
public import OAI.NumberTheory.Langlands.LatticeModifications.CostLaw

/-!
# Renewal pay

A wage is a recipe, with a pose region of (width, fee) pairs.
In basic mode, earnings are bare: the recipe's assembled quotient,
independent of fee. In paid mode, use cuts on the meal objects (at
a given width and fee). Earnings are their spread in the assembled
quotient.

We define these on raw batches; intended on poses, and Swell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Cube PIT Supply
open scoped Ac

section

variable {C : Ac} [Abel C]

structure Pocket (X : C) where
  obj : C
  insert : Mor obj X

namespace Pocket

variable {X Y : C}

def whole (X : C) : Pocket X := ⟨X, aid X⟩

def cut (S : Sb X) : Pocket X := ⟨S.obj, S.incl⟩

def take (paid : Bool) (S : Sb X) : Pocket X :=
  if paid then cut S else whole _

def map (x : Pocket X) (y : Pocket Y) (f : Mor X Y) : Mor x.obj y.obj :=
  Classical.epsilon (fun g => g ≫ₐ y.insert = x.insert ≫ₐ f)

def takeMap (paid : Bool) (S : Sb X) (T : Sb Y) (f : Mor X Y) :
    Mor (take paid S).obj (take paid T).obj :=
  match paid with
  | false => f
  | true => map _ _ f

end Pocket

end

variable {I : Type} {M : Machine I} [Serre.Available.{0}]

/-- Cut rule on meals. -/
abbrev Credit (U : UFrame I) (p : Lamps M) :=
  Qty → ℚ → (a : Batch M.N) → Sb (meal U p a)

structure Wage (U : UFrame I) (p : Lamps M) (Z : Type) where
  recipe : Recipe U p Z
  pose : Qty → ℚ → Prop
  credit : Option (Credit U p) := none

variable {U : UFrame I} {p : Lamps M} {Z : Type}

/-- Bare wage: appointments only at fee zero. -/
def Recipe.wage (r : Recipe U p Z) (wide : Qty → Prop) : Wage U p Z where
  recipe := r
  pose x b := wide x ∧ b = 0

namespace Wage

variable (w : Wage U p Z)

def cut : Credit U p := w.credit.getD (fun _ _ _ => ⊤)

/-- The two cuts respected by a tape step. -/
structure Paid (x : Qty) (b : ℚ) (x' : Qty) (b' : ℚ) {a a'} (f : Tape M a a') : Prop where
  sends : ∀ z, (mealMap U p f).push (w.recipe.k x a z) ≤ w.recipe.k x' a' z
  carries : (mealMap U p f).push (w.cut x b a) ≤ w.cut x' b' a'

end Wage

variable [GeneralizedBooleanAlgebra Z]

def Recipe.total (r : Recipe U p Z) (z : Z) (x : Qty) (a : Batch M.N) :
    DeltaData Z (meal U p a) :=
  collect z (r.k x a)


namespace Wage

variable (w : Wage U p Z) (z : Z) (x : Qty) (b : ℚ)

def share (a : Batch M.N) : Sb (w.recipe.total z x a).obj :=
  Classical.epsilon fun S => IsLUB (Set.range (fun i =>
    ((w.recipe.total z x a).β i).push (w.cut x b a))) S

def pocket (a : Batch M.N) : Pocket (w.recipe.total z x a).obj :=
  .take w.credit.isSome (w.share z x b a)

def earns (a : Batch M.N) : (bowl U p).C := (w.pocket z x b a).obj

def map (x' : Qty) (b' : ℚ) {a a'} (f : Tape M a a') :
    Mor (w.earns z x b a) (w.earns z x' b' a') :=
  Pocket.takeMap w.credit.isSome _ _
    (act (w.recipe.total z x a).β (w.recipe.total z x' a').β (mealMap U p f))


end Wage

/-- No unresolved gap at any layer of a raw cube of edge maps.
No complex condition implied. -/
def NoGap {C : Ac} [Abel C] {n : ℕ} (X : Vtx n → C)
    (e : ∀ v w, Edge v w → Mor (X v) (X w)) :=
  ∀ k, demand X e (fun _ => ⊤) (fun _ => ⊥) k ≤
    supply X e (fun _ => ⊤) (fun _ => ⊥) k

namespace Wage

variable {n : ℕ}

section

variable (w : Wage U p Z)
variable (B : Box M n) (x : Vtx n → Qty) (b : Vtx n → ℚ)

/-- The raw cubical test (no pose implicit). -/
structure Honors : Prop where
  edges (v t : Vtx n) (e : Edge v t) : w.Paid (x v) (b v) (x t) (b t) (B.edge v t e)
  clears (z : Z) : NoGap (fun v => w.earns z (x v) (b v) (B.obj v))
    (fun v t e => w.map z (x v) (b v) (x t) (b t) (B.edge v t e))

end

variable (s : Station I) (v : Viewer M) (w : Wage s.U v.lamp Z)
variable (y : Qty) (g : ℚ) (φ : Flight M n)

def Works (x : Qty) (b : ℚ) (a : Batch M.N) :=
  w.Honors (φ.box v a) (fun t => x + level t • y) (fun t => b + level t • g)


/-- Valid placed flight, at one pin and compatible clearance. -/
def Placed (m : I → Marker) (x : Qty) (c : ℝ) (a : Batch M.N) :=
  (∃ t, Swell M s x a t m c) ∧
    apartFrom s a.use φ.all ∧ s.Before φ.all (fun i => (m i).word)

/-- Renewal license: flight pays after all compatible placements with
this pin, from any pose. -/
def License (m : I → Marker) :=
  ∀ x b, w.pose x b → ∀ c a, Placed s φ m x c a → w.Works s v y g φ x b a

/-- The much weaker request, useful for issuance. -/
def Test (m : I → Marker) :=
  ∀ x b, w.pose x b → ∀ c : ℝ, 0 < c →
    ∃ a, Placed s φ m x c a ∧ w.Works s v y g φ x b a

def Demand (r : Route M) (m : I → Marker) :=
  Abundance s.U r (fun y g _ φ => w.Test s v y g φ m)

/-- Renews a route at this pin: *all* its flights licensed. -/
def Renews (r : Route M) (m : I → Marker) :=
  ∀ y g n (φ : Flight M n), r.Works y g φ → w.License s v y g φ m

end Wage
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

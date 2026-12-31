module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Primed

/-!
# Scalar Train interface for a single paid move

Convenience wrappers using a fixed multi-axes plan.
Train is calibrated to one volume rate, but no absolute rate
schedule is part of the train.
We do not here treat the more restrictive renewal moves.

Coordinates of a station: x,U,F,m,
and a Cart containing `recipe` and all unilateral XP torches.

Fixed plan: a Map including wide widths, slot picks and poses.
Twin in the map picks slot names; its faces are dummy.

Train: between two stations for one Map and one volume rate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide XP Stereo
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {σ : Theme I} {τ : Theme J}
variable {x : Years K σ} {y : Years K τ}
variable {U : UFrame I} {V : UFrame J}
variable {F : Face} {t : Twin} {p : x.Buttons} {s : ℕ → ℕ} {m : σ.Records}
variable {α : Type}

/-- Paid route plan for scalar transfer. -/
structure Map (α : Type) where
  twin : Twin
  wide : Qty → Prop
  S : α → Finset ℕ
  T : α → Finset ℕ
  slots (i) : Adapted twin (S i) (T i)
  pose : α → Qty → ℚ → Prop
  width (i q b) : pose i q b → wide q

/-- Paid station data. -/
structure Cart (x : Years K σ) (U : UFrame I) (F : Face) (m : σ.Records)
    (Z α : Type) where
  recipe : Recipe U (x.lamp m) Z
  torch : α → Narrow x

def Cart.wage (a : Cart x U F m Z α) (D : Map α) (i : α) :
    Wage U (x.lamp m) Z :=
  salary (a.torch i) U F m (D.S i) (D.pose i) a.recipe

variable [GeneralizedBooleanAlgebra Z]
variable {H : Face} {n : τ.Records}
variable {D : Map α} {a : Cart x U F m Z α} {b : Cart y V H n Z α}
local notation "X" => x.harbor U F m
local notation "Y" => y.harbor V H n

/-- Scalar standing at a paid station.
Account is exposed for use in renewal independently. -/
structure Stop (D : Map α) (a : Cart x U F m Z α) : Prop where
  bank : Nonempty (Bank X D.twin a.recipe D.wide)
  account (i) : Account (a.torch i) U F m (D.S i) (D.T i) (D.pose i)

noncomputable def Stop.purse (h : Stop D a) : Bank X D.twin a.recipe D.wide :=
  Classical.choice h.bank

theorem Stop.circulates (h : Stop D a) (i : α) :
    Circulates X D.twin D.wide (a.wage D i) :=
  (h.account i).circulates h.purse.toGeo a.recipe (D.slots i) (D.width i)

theorem Stop.make (law : Whistle) {a : Cart x U t.face m Z α}
    (sh : shape t = D.twin) (h : Tide.Ready U p s t m)
    (bank : Nonempty (Bank (x.harbor U t.face m) t a.recipe D.wide))
    (ok : ∀ i, Permit (a.torch i) U t.face m p s (D.S i) (D.pose i)) :
    Stop D a where
  bank := by rw [← sh]; exact ⟨(Classical.choice bank).shape⟩
  account i := by
    have d : Adapted (shape t) (D.S i) (D.T i) := by rw [sh]; exact D.slots i
    exact (ok i).account law h d

structure Along (D : Map α) (a : Cart x U F m Z α) (b : Cart y V H n Z α)
    (B : Bight X Y) (c : ℝ) : Prop where
  left : Stop D a
  right : Stop D b
  bridge : Nonempty (Bridge B)
  pass : B.Pass D.wide a.recipe b.recipe
  tie (i) : Tied B (a.wage D i) (b.wage D i)
  volume (q : Qty) : D.wide q → right.purse.vol q = c * left.purse.vol q

/-- Receipt for one move of scalar transfer.
For use in renewal we expose `Along` for the particular Bight. -/
def Train (D : Map α) (a : Cart x U F m Z α) (b : Cart y V H n Z α)
    (c : ℝ) : Prop :=
  ∃ B, Along D a b B c

theorem Along.train {B : Bight X Y} {c} (g : Along D a b B c) : Train D a b c :=
  ⟨_,g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

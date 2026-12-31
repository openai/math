module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.ULPlan.Total
public import OAI.NumberTheory.Langlands.Revenue

/-!
# Recipe

Mask kernels and their prescribed usage for the positive receipt.
Both unary and binary uses; no slot splitting required here.

Mask-kernel syntax is total, e.g. no geometry field for a bad year.
Swell syntax keeps the exact yearly width, common high marker, and
normalized mass witness. Swell uses `Approaches` (so no pad error).
No yaw in this file.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I}

/-- A batch with usage witnesses. Intent: through all positive usages. -/
structure Swell (M : Machine I) (s : Station I)
    (x : Qty) (a : Batch M.N) (y : I → Qty) (m : I → Marker) (c : ℝ) : Prop where
  marked : Marked (M := M) (D := Unit) s m ⟨a, x, y, ()⟩
  white : s.F.White x
  mass : Tendsto (fun i => weight M a i * s.unit m i) s.U.f (𝓝 c)

abbrev plank (U : UFrame I) (p : Lamps M) :=
  Heart.plan U (fun i => (p i).H)

variable [Serre.Available.{0}]

abbrev bowl (U : UFrame I) (p : Lamps M) :=
  Heart.step U (fun i => (p i).H)

@[instance_reducible]
def meal (U : UFrame I) (p : Lamps M) (a : Batch M.N) : (bowl U p).C :=
  (plank U p).totalObj (glow p a)

@[instance_reducible]
def mealMap (U : UFrame I) (p : Lamps M) {a a' : Batch M.N} (f : Tape M a a') :
    Mor (meal U p a) (meal U p a') :=
  (plank U p).totalMap _ _ (f.map p)

/-- Positive recipe, with usage assessed by `Recipe.Good`. -/
structure Recipe (U : UFrame I) (p : Lamps M) (Z : Type) where
  k (x : Qty) (a : Batch M.N) (z : Z) : Sb (meal U p a)

variable {p : Lamps M} {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- License at fixed era station, with an aperture/width domain and a demand. -/
structure Recipe.Good (s : Station I) (r : Recipe s.U p Z)
    (wide : Qty → Prop) (fee : Qty → Z → ℝ) : Prop where
  earns {x a y m c} : wide x → Swell M s x a y m c →
    Revenue (r.k x a) (fun z => c * fee x z)
  sends {x a y m c x' a' y' m' c'} :
    wide x → Swell M s x a y m c →
    wide x' → Swell M s x' a' y' m' c' →
    x ≤ x' → (∀ᶠ i in s.U.f, y i ≤ y' i) → ∀ (f : Tape M a a') (z),
      (mealMap s.U p f).push (r.k x a z) ≤ r.k x' a' z

/-- Value calibration. -/
structure Worthy (s : Station I) (p : Lamps M) (vol : Qty → ℝ) : Prop where
  fits {x a y m c} : Swell M s x a y m c → (plank s.U p).ok (glow p a)
  price {x a y m c} : Swell M s x a y m c → len _ (meal s.U p a) = c * vol x

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

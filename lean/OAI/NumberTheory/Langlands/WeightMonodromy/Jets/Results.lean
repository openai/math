module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Entry
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom
public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Contacts
public import OAI.NumberTheory.Langlands.WeightMonodromy.Subfield
public import OAI.NumberTheory.Langlands.FinPlace.Phase

/-!
# Local entropy jet theorem

Cabinet for one local geometry in a loom. For each embedding of a label
field into Cp, and tile anchor prime p, simultaneously:
* projection (pressure ramps tested against the finite slots)
* canvas (rectangle calculus and contacts), at the phase of the
  underlying label-field place.

We include this place as an extra index in the data, for convenience.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open EN Arrows MT Fold Thick Filter

variable {V : Type} {n : V → ℝ}

section

variable [EmAtlasTheorem] [AtlasTheorem]

/-- Coordinates including name of the phase place. -/
structure Site (K : GField) (q : Nat.Primes) [Fact q.val.Prime] where
  emb : K →+* Cp q
  place : FinPlace K
  over : place.p = q
  norm (x : K) : ‖emb x‖ = place.toPlace.abv x

/-- Collection of all jet outputs. -/
structure Cabinet (L : Loom n) (v : V) (q : Nat.Primes) [Fact q.val.Prime] where
  projection {K : GField} : Site K q → (p : Nat.Primes) → Projection (L.world.loc v) K p
  canvas {K : GField} : Site K q → (p : Nat.Primes) → Canvas L.desk K p v

namespace Cabinet

variable {L : Loom n} {v : V} {q : Nat.Primes} [Fact q.val.Prime]
    (A : Cabinet L v q)
    {gs : ℕ → Geo finiteKit}
    (l : GeoLimit gs (L.world.loc v))
    (ds : ∀ j, Jets (gs j) q)

/-- Properties over one label field. -/
structure Law {K : GField} (w : Site K q) (p : Nat.Primes) : Prop where
  phase : (A.canvas w p).phase = w.place.phaseData
  canvasLaw : (A.canvas w p).Law L.stationary
  contact : (A.canvas w p).Contact q
  testing : (A.projection w p).Testing l (series ds K w.emb) w.place.phaseData
  precise : (A.projection w p).Precise w.place.phaseData q
  read (D x) {δ : Digits} (hδ : 0 ≤ δ) (t) :
    L.read v (tile K p D).row 0 t ((A.canvas w p).plus D x δ 0 t) =
      (A.projection w p).plus D x δ t

/-- Cabinet with laws and extension compatibility. -/
structure Sound : Prop where
  law {K : GField} (w : Site K q) (p : Nat.Primes) : A.Law l ds w p
  under {K K' : GField} (h : K ≤ K') {w : Site K q} {w' : Site K' q}
    (hmap : w'.emb.comp (GField.incl h) = w.emb) (p : Nat.Primes) :
    (A.canvas w p).Under (A.canvas w' p) h

end Cabinet
end

/-- Local jet construction theorem. -/
class Results : Prop where
  produce [EmAtlasTheorem] [AtlasTheorem] {V : Type} {n : V → ℝ}
    {gs : ℕ → Geo finiteKit} [∀ j, Control (gs j)] [∀ j, Split (gs j)]
    (L : Loom n) (v : V) (l : GeoLimit gs (L.world.loc v))
    {q : Nat.Primes} [Fact q.val.Prime] (ds : ∀ j, Jets (gs j) q)
    (h : ∀ᶠ j in U.f, Built .base (ds j)) :
    ∃ A : Cabinet L v q, A.Sound l ds

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets

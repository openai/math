module
public import OAI.NumberTheory.ShaFiniteness.Green.Amb
public import OAI.NumberTheory.RankCircuits.EC.Atlas
public import OAI.NumberTheory.RankCircuits.Place.Height

/-!
# Absolute sums and heights — definitions

All ambient points throughout this file are complex torus points for
the model `E`. We have a single ambient field for them, via chosen
isomorphisms of algebraically closed fields. We vary over all such
isomorphisms (`World`). We only integrate functions of these
isomorphisms factoring through their restrictions to a number field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


variable (E : Geo)

/-- Point subgroup defined over K. -/
def Defined (K : Amb) : AddSubgroup Pt where
  carrier := {P | ∀ g, Fixes g K → E.auto g P = P}
  zero_mem' := fun _ _ => map_zero _
  add_mem' {x y} hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  neg_mem' {x} hx g hg := by rw [map_neg, hx g hg]

abbrev Algebraic := Defined E alg

/-- Change world by an automorphism. -/
def wact (w : World) (g : AutC) : World :=
  match w with
  | .inf e => .inf (g.trans e)
  | .fin e => .fin (g.trans e)

/-- Restrict a world to a place (embedding) of K. -/
def place (K : Amb) (w : World) : Place K :=
  match w with
  | .inf e => .arch (e.toRingHom.comp K.val.toRingHom)
  | .fin e => .fin ⟨_, e.toRingHom.comp K.val.toRingHom⟩

/-- A function of absolute places factors through embeddings of K. -/
def Over (K : Amb) {α} (f : World → α) : Prop :=
  ∀ ⦃w w'⦄, place K w = place K w' → f w = f w'

/-- Domain of absolute summation. -/
structure WFinite (f : World → ℝ) : Prop where
  field : ∃ (K : Amb), NumberField K ∧ Over K f
  fin : ∀ᶠ p : Nat.Primes in cofinite, ∀ (w : ℂ ≃+* Cp p), f (.fin w) = 0

/-- Sum over absolute places; meaningful on `WFinite` functions.
Uses classical choice for an arbitrary linear extension to *all* functions.
This avoids side conditions for additivity. -/
def asum : (World → ℝ) →ₗ[ℝ] ℝ := Classical.epsilon fun l =>
  ∀ (K : Amb) [NumberField K] (f : Place K → ℝ), (∀ᶠ v in cofinite, f v = 0) →
    l (fun w ↦ f (place K w)) = psum f

open Classical in
/-- Multiplicative Green function; patched to be one at zero. -/
def green (w : World) (P : Pt) : ℝ :=
  if P = 0 then 1 else E.delta w P

/-- Canonical height, meaningful on algebraic points. -/
def height (P : Pt) : ℝ := -asum (fun w ↦ Real.log (green E w P))

end OAI.NumberTheory.ShaFiniteness

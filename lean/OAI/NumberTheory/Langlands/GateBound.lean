module

public import OAI.NumberTheory.Langlands.SemiRotor
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Thin gates via non-unit rotors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
universe u v
variable {N : Ac.{u}} {C : Ac.{v}} [Tensor N]

/-- An input through which to supply the right argument. -/
structure Valve (Y : N) where
  source : N
  battery : N
  feed : Mor source (Y ⊗ₒ battery)

variable [Abel C]

/-- All rectangles have small deficiency (the estimate before inserting a gate). -/
def GateBound (S : SemiAct C N) (r : N → ℝ) (ℓ : Length C ℝ)
    {X Z : C} {Y : N} (f : Mor (S X Y) Z) (size err : ℝ) : Prop :=
  ∀ (E : N), 0 < r E → ∀ U : Sb (S X E),
    size * ℓ.sb U ≤ ℓ.sb ((S.carried f E).push ((S.right Y).sub U)) + err * r E

/-- The estimate after using the valve. -/
def Valve.Drip {Y : N} (v : Valve Y)
    (S : SemiAct C N) (r : N → ℝ) (ℓ : Length C ℝ) (size : ℝ) : Prop :=
  ∀ {X Z : C} (f : Mor (S X Y) Z) (err : ℝ),
    GateBound S r ℓ f size err → ℓ.sb (S.insert v.feed f).ker ≤ err

def thickValve {Y : N} (A B : N) (w : Spigot (Y ⊗ₒ B)) : Valve Y where
  source := w.carrier ⊗ₒ A
  battery := B ⊗ₒ w.carrier ⊗ₒ A
  feed := w.val ▷ₐ A ≫ₐ (tAssoc ..).hom ≫ₐ (tAssoc ..).hom


class ThickValveAPI : Prop where
  drip
    {N : Ac.{u}} {C : Ac.{v}} [Tensor N] [Abel C]
    {S : SemiAct C N} {r : N → ℝ} {ℓ : Length C ℝ} (spec : S.RotorSpec r ℓ)
    {size : ℝ} (hs : 0 < size) {A B : N} (ha : r A = size) (hb : r B = size⁻¹)
    {Y : N} {w : Spigot (Y ⊗ₒ B)} (hw : w.Rotor r) :
      (thickValve A B w).Drip S r ℓ size

section Passive

variable [Abel N] [Measured N]

/-- Rectangle lower gap bound. Here padding on the left for minimal braiding. -/
def GapBound {X Y : N} (K : Sb (X ⊗ₒ Y)) (size err : ℝ) : Prop :=
  ∀ (E : N), 0 < len N E → ∀ U : Sb (E ⊗ₒ X),
    size * rk U ≤ gap ((tAssoc ..).hom.push ((tRight Y).sub U))
      ((tLeft E).sub K) + err * len N E

end Passive

end OAI.NumberTheory.Langlands

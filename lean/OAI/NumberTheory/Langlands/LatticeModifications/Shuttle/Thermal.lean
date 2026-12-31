module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Steam
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pantry.Hearth
public import OAI.NumberTheory.Langlands.Probe.CurryAPI
public import OAI.NumberTheory.Langlands.Probe.PricingAPI

/-!
# Heating a sweep by complementary pricing (seam)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Stem Probe

variable {I : Type} {U : UFrame I}
variable [RoofLaw] [BUP.Law] [U.CI] [PricingAPI]
variable {b c : Bay U} {ι : Type} [Fintype ι] {d : ι → ℕ} {m : ℤ}

abbrev spring (c : Bay U) (d : ι → ℕ) :=
  Probe.price d ⟨c.price, c.matchNow.complete⟩

variable {D : DGCat.{0}} [Stable D]
variable (P : Price D.triCat) (ζ : ι → ℂ)
variable (Ω : Enh D (Probe.cat ℚ d c.sea))
variable (J : Enh D (Probe.cat ℚ (Sum.elim d d) c.sea))
variable (ac : AxisCurry ℚ d d c.sea)

/-- The two displays supply a primary and a nested-dramatization probe.
No compatibility required. -/
structure Spring : Prop where
  upper : ζ ∈ Probe.upper
  regular : P.Regular
  display : P.Display (spring c d ζ) Ω.h
  dual (α β) : α ∈ Probe.upper → β ∈ Probe.upper → α + β = ζ →
    P.Display (spring c (Sum.elim d d) (Sum.elim α β)) J.h

variable (r : Run ι m)

abbrev Act :=
  Theater r.patch P (spring c d ζ) c.arch (Probe.cat ℚ d c.sea)

abbrev drama : D.Obj ⥤ (SubLine.cat d r.patch (Probe.cat ℚ d c.sea)).Obj :=
  J.h ⋙ ac.cur.h ⋙ (SubLine.restrict _ _ _).h

/-- Constant joint display over the rectangle. -/
structure Bath : Prop where
  sound : Sound r P c.price (spring c d ζ) Ω.h
  performs : ∃ a : Act (c:=c) (d:=d) P ζ r, a.joint = drama J ac r ∧
    ∀ (b : Bay U) [b.Coins], ∃ t : Pantry.Temp b d,
      (∀ g, Pantry.Warm t g a) ∧
      ∀ n {X Y} (f : X ⟶ Y), Leg (t n).toCuts (r.θ n) f → Steams c f

class Thermal : Prop where
  bathe
    {I : Type} {U : UFrame I} [RoofLaw] [BUP.Law] [U.CI] [PricingAPI]
    {c : Bay U} [c.Coins] {ι : Type} [Fintype ι] {d : ι → ℕ}
    {D : DGCat.{0}} [Stable D] {P : Price D.triCat} {ζ : ι → ℂ}
    {Ω : Enh D (Probe.cat ℚ d c.sea)}
    {J : Enh D (Probe.cat ℚ (Sum.elim d d) c.sea)}
    (h : Spring P ζ Ω J) (ac : AxisCurry ℚ d d c.sea)
    (m : ℤ) (p : ℝ) (l u : ι → ℚ) (lu : ∀ i, l i < u i)
    (pay : - (m : ℝ) - 1 < p - Probe.right d ζ (Probe.real l))
    (X : Diag seq D) :
    ∃ r : Run ι m, (∀ i, l i < r.floor i) ∧ (∀ i, r.ceiling i < u i) ∧ r.p = p ∧
      r.Ticket d P X ∧ Bath P ζ Ω J ac r

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MoonFinder.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget
public import OAI.NumberTheory.Langlands.Stock.Inert

/-!
# Metered receipt on a backed camera
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


set_option autoImplicit false

open Tide

/-- All live coupons calibrated. -/
class Metered : Prop where
  coupon {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
    {c : Seal.Mode} {τ : XP.Narrow (f.years I)} {k : ℚ}
    {b : MoonFinder f U F m c τ k}
    {p : (f.years I).Buttons} {s : ℕ → ℕ} :
    f.W.Inert → Primed U p s F m → τ.Backed U F k m p s →
    ∃ vol, b.Coupon vol ∧ Continuous vol

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

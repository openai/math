module

public import OAI.NumberTheory.Langlands.Price.HalfComplete
public import OAI.NumberTheory.Langlands.Price.RankDef
public import OAI.NumberTheory.Langlands.Price.RCostDef
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.DG.SeqGo

/-!
# Convergence of diagrams in a price

P4 `phase-measures`, `presentations`. We work throughout with diagrams of shape
`DG.seq` or `DG.twr`. A cocone means a diagram map to a diagram with invertible
transitions.

Three flavors of convergence of cocones, in decreasing strength:
* `SeqConv`: uniform phase bounds, total cone mass tends to zero.
* `SRC`: cone readings tend to zero (at each fixed floor).
* `ProfileConv`: error sequence has zero profile; at each fixed floor
  eventually each object contributes arbitrarily little along transitions.

Nullity and convergence criteria will be proved via the UP of the colimit.
Only the first notion is also needed in the inverse direction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

variable {D : DGCat.{0}} [Stable D] (P : Price D.triCat)

/-! ## Summits -/

abbrev SeqSummit (X : Diag seq D) : Prop := P.DirectSummit X.ob X.step
abbrev TwrSummit (X : Diag twr D) : Prop := P.InverseSummit X.ob X.back

/-- Strong convergence cocone for phase bounded sequences. -/
structure SeqConv {X Y : Diag seq D} (f : X ⟶ Y) : Prop where
  isConst : seq.IsConst Y
  bounded : P.Bounded X.ob
  error : Tendsto (fun i : ℕ => P.cost (atV f i)) atTop (𝓝 0)

structure TwrConv {X Y : Diag twr D} (f : X ⟶ Y) : Prop where
  isConst : twr.IsConst X
  bounded : P.Bounded Y.ob
  error : Tendsto (fun i : ℕ => P.cost (atV f i)) atTop (𝓝 0)

/-! ## Strong rank convergence -/

/-- The sequence converges via f in the sense of vanishing errors through
each fixed bounded phase range. Similar to LC, but
allows tails at either end. -/
structure SRC {X Y : Diag seq D} (f : X ⟶ Y) : Prop where
  isConst : seq.IsConst Y
  error : P.VanishingErrors (atTop : Filter ℕ) (atV f)

/-- A criterion for admitting an SRC cocone. -/
structure StrongSeq (X : Diag seq D) : Prop where
  cauchy (p : ℝ) (ε : ℝ) (h : 0 < ε) : ∀ᶠ i : ℕ in atTop, ∀ ⦃j⦄ (hij : i ≤ j),
    P.rcost p (X.go hij) < ε
  compact : ∃ a b, ∀ p ∉ Set.Icc a b, Tendsto (fun i : ℕ => P.r p (X.ob i)) atTop (𝓝 0)

/-! ## Profiles -/

/-- An upper bound for the profile at the given floor. -/
def Cap (X : Diag seq D) (p v : ℝ) : Prop :=
  ∀ w : ℝ, v < w → ∀ i, ∃ j, ∃ h : i ≤ j, P.rk p (X.go h) < w

def NullProfile (X : Diag seq D) : Prop := ∀ p, P.Cap X p 0

structure ProfileConv {X Y : Diag seq D} (f : X ⟶ Y) : Prop where
  isConst : seq.IsConst Y
  null : P.NullProfile ((seq ⤇ D).triCat.coneObj f)

/-- A criterion for admitting a ProfileConv cocone. -/
structure FiniteProfile (X : Diag seq D) : Prop where
  finite (p : ℝ) : ∃ v, P.Cap X p v
  compact : ∃ a b, ∀ p ∉ Set.Icc a b, P.Cap X p 0

end OAI.NumberTheory.Langlands.Price

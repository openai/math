/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Rectangle.Port
public import OAI.NumberTheory.RankCircuits.Analytic.PNT

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Square
open scoped Classical

set_option synthInstance.maxSize 4096

/-- Data shared across setups. A ratio-prime trio. -/
structure Fixture (z : Station) where
  p₀ : HPrime
  p₁ : HPrime
  p₂ : HPrime
  has₀ : z.Has p₀
  has₁ : z.Has p₁
  has₂ : z.Has p₂
  ne₀ : p₀ ≠ z.q
  ne₁ : p₁ ≠ z.q
  ne₂ : p₂ ≠ z.q
  ne₀₁ : p₀ ≠ p₁
  ne₀₂ : p₀ ≠ p₂
  ne₁₂ : p₁ ≠ p₂
  num₀ : p₀.num ≼ 1
  num₁ : p₁.num ≼ 1
  num₂ : p₂.num ≼ 1
  small : z.q.num ≼ 1
  ram (p : HPrime) : z.k.Ram p → p.num ≼ 1
  diff (p : HPrime) : p ≠ z.q → z.k.diff p ≼ 1
  effective : PNT.Effective

attribute [trop_trigger HPrime.num] Fixture.num₀ Fixture.num₁ Fixture.num₂

/-- SQ setup.

* Ω strong invariance
* R remote frequency
* J global rigidity
* T global length
* W expansion width
* f transfer
* g sweep end precision
-/
structure Setup (z : Station) extends Fixture z where
  g : Scale
  f : Scale
  W : Scale
  T : Scale
  J : Scale
  R : Scale
  Ω : Scale
  gaps : ⊥ < g ∧ g < f ∧ f < W ∧ W < T ∧ T < J ∧ J < R ∧ R < Ω ∧ Ω < z.u
  logR : g.Mod (hlog R.v)
  logn : g.Mod (hlog z.n)
  logdg : g.Mod (hlog z.k.dg)
  cover (p : HPrime) : R.v ≤ p.num^2 → p.num ≤ R.v^2 → z.Has p

namespace Setup

attribute [trop_trigger hlog] logR

variable {z : Station} (k : Setup z)

@[trop_trigger Scale.v] theorem gaps_T :
    (1 ≺ k.T.v) ∧ ⊥ < k.T ∧ k.T < z.u := by
  trop [k.gaps]

@[trop_trigger Scale.v] theorem gaps_f :
    (1 ≺ k.f.v) ∧ ⊥ < k.f ∧ k.f < k.T ∧ k.T < z.u := by
  trop [k.gaps]

@[trop_trigger Scale.v] theorem gaps_R :
    (1 ≺ k.R.v) ∧ ⊥ < k.T ∧ k.T < k.R ∧ k.R < z.u := by
  trop [k.gaps]

@[trop_trigger Scale.v] theorem gaps_g :
    (1 ≺ k.g.v) ∧ ⊥ < k.g ∧ k.g < k.f ∧ k.f < k.T ∧ k.T < z.u := by
  trop [k.gaps]

@[trop_trigger Scale.v] theorem gaps_W :
    (1 ≺ k.W.v) ∧ ⊥ < k.f ∧ k.f < k.W ∧ k.W < k.T ∧ k.T < z.u := by
  trop [k.gaps]

@[trop_trigger Scale.v] theorem gaps_J :
    (1 ≺ k.J.v) ∧ ⊥ < k.T ∧ k.T < k.J ∧ k.J < k.R ∧ k.R < z.u := by
  trop [k.gaps]

@[trop_trigger Scale.v] theorem gaps_Ω :
    (1 ≺ k.Ω.v) ∧ ⊥ < k.T ∧ k.T < k.R ∧ k.R < k.Ω ∧ k.Ω < z.u := by
  trop [k.gaps]

end Setup

end OAI.NumberTheory.RankCircuits.SQ

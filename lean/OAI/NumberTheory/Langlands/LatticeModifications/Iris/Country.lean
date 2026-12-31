module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Desk
public import OAI.NumberTheory.Langlands.Mask.Tiny

/-!
# The geometry used in visibility

This file packages some features of the *unary* occupation geometry
and of contact. A country gives occupation fees on sites, masks with
an area, and a contact incidence relation. Widths here are positive
multiples of a fixed direction. It's not required to engineer contact
or unary energies at the level of literal products of spaces of sections.

`Sunny` is a sufficient supply of geometric sector data (sectors using
the partial-generation, or PG, energy win). Think of:
* `x` — input width
* `v` — width of a small increment in the horizontal axis
* `y` — width of the satellite
* `l u` — endpoints of a slot **inside** the tiny aperture.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Filter

abbrev Fee (Z : Type) := Z → ℝ

open Classical in
def badge {Z : Type} (b : ℝ) (s : Z → Prop) : Fee Z :=
  fun z => if s z then b else 0

def plus {Z : Type} (f : Fee Z) (b : ℝ) : Fee Z := fun z => f z + b

/--
* `earns x f c`: unary receipt at width `x`, energy `c`;
* `covers f g`: paying fee `f` in the satellite suffices to pay `g`;
* `sufficient f g`: analogous implication for fees on a pair;
* `spoil c δ`: allowed cusp loss fraction `δ` on mask `c`.
-/
structure Country (Z M : Type) where
  gross : ℝ → ℝ
  dim : ℕ
  area : M → ℝ
  factor : ℝ
  hit : M → ℝ → Z × Z → Prop
  earns : ℝ → Fee Z → ℝ → Prop
  covers : Fee Z → Fee Z → Prop
  sufficient : Fee (Z × Z) → Fee (Z × Z) → Prop
  spoil : M → ℝ → Prop

variable {Z M : Type}

namespace Country

variable (g : Country Z M)

def paid (x : ℝ) (f : Fee Z) : Prop := ∃ c, g.earns x f c

def mass (Ω : M) (a : ℝ) := g.factor * g.area Ω * a^g.dim

def mark (c : M) (u t : ℝ) := badge (u*t) (g.hit c t)

def flag (h : Fee Z) (c : M) (u t : ℝ) : Fee (Z × Z) :=
  fun z => h z.1 + g.mark c u t z


/-- A satellite well with a region of full height. -/
structure Well (Z : Type) where
  region : Z → Prop
  shape : Fee Z
  ρ : ℝ

structure Filled (w : Well Z) (y t u : ℝ) : Prop where
  nonneg : 0 ≤ w.ρ
  range (z) : w.shape z ∈ Set.Icc 0 t
  peak (z) : w.region z → w.shape z = t
  earns (a : ℝ) (ha : a ∈ Set.Icc 0 u) :
    g.earns y (a • w.shape) (w.ρ * t * a^(g.dim+1) / (g.dim+1 : ℝ))
  covers (a : ℝ) (ha : a ∈ Set.Icc 0 u) :
    g.covers (badge (a*t) w.region) (a • w.shape)

/-- Sector data. -/
structure Ray (Z : Type) where
  I : Type
  [fin : Fintype I]
  h : Fee Z
  q : Fee Z
  bump : I → Fee Z
  bid : I → Fee Z
  inner : I → Well Z
  outer : I → Well Z
  b : ℝ
  D : ℝ
  L : ℝ
  t : ℝ

attribute [instance] Ray.fin

namespace Ray
variable (R : Ray Z)

def all : Fee Z := R.h + ∑ i, R.bump i

def fee := R.h + R.q

def w (u : ℝ) := u * R.t

def screen (i : R.I) (w : ℝ) := badge w fun z => 0 < R.bump i z

def test (h : Fee Z) (i : R.I) (w : ℝ) :=
  Tariff.toll (h + R.screen i w) (badge w (R.inner i).region)
end Ray

def Shifted (x : ℝ) (f : Fee Z) : Prop :=
  ∃ f₀ c, g.paid x f₀ ∧ Fair f₀ ∧ 0 ≤ c ∧ f = plus f₀ c

/--
Certificate for a slot of mass `s`, inside the aperture; cap and additional
relative error are bounded by `H`. `outward` says that bids and the
lower-slope outer well pay contact atop the base charge. `inward` is
the key reverse implication (for example by adjusting a satellite site
to an equivalent one hitting contact).
-/
structure Shines (R : Ray Z) (Ω : M) (δ x v y l u s H : ℝ) : Prop where
  b_pos : 0 < R.b
  D_pos : 0 < R.D
  L_in : R.L ∈ Set.Ioo l u
  t_pos : 0 < R.t
  w_low : 2*R.b ≤ R.w u
  w_high : R.w u ≤ (R.L-l) * R.D
  w_small : R.w u ≤ H
  h_paid : g.paid x R.h
  q_paid : g.paid (v/2) R.q
  h_range (z) : R.h z ∈ Set.Icc 0 H
  q_range (z) : R.q z ∈ Set.Icc 0 H
  bump (i z) : R.bump i z ∈ Set.Icc 0 R.b
  picked (i) : g.paid x (R.h + R.bump i)
  profit : ∃ c d, g.earns x R.h c ∧ g.earns x R.all d ∧
    R.b * (1-δ-H) * g.gross x ≤ d-c
  bid (i) : g.Shifted (v/2) (R.bid i)
  high (i z) : R.q z ≤ R.bid i z
  tight (i z) : 0 < R.bump i z → R.bid i z = R.q z
  slack (i j) (hij : i ≠ j) (z) : 0 < R.bump i z → R.q z + R.w u ≤ R.bid j z
  inner (i) : g.Filled (R.inner i) y R.t u
  outer (i) : g.Filled (R.outer i) y R.D R.L
  mass (i) : s + (R.outer i).ρ * R.L^g.dim <
    (R.inner i).ρ * (u - 2*R.b / R.t)^g.dim
  outward (i) :
    g.flag R.q Ω R.L R.D ≤ Tariff.toll (R.bid i) (R.L • (R.outer i).shape)
  inward (i) (h : Fee Z) (hh : Fair h) :
    g.sufficient (plus (g.flag h Ω u R.t) (R.w u)) (R.test h i (R.w u))


variable [GeneralizedBooleanAlgebra M]

structure Sunny (K : ℝ) : Prop where
  K_pos : 0 < K
  dim_pos : 0 < g.dim
  factor_pos : 0 < g.factor
  gross_nn {x} : 0 < x → 0 ≤ g.gross x
  area_nn (c) : 0 ≤ g.area c
  area_add : Mask.Add g.area
  hit_bot (t z) : ¬ g.hit ⊥ t z
  hit_sup (c d t z) : g.hit (c ⊔ d) t z ↔ g.hit c t z ∨ g.hit d t z
  spoil_eventually (ε : ℝ) (hε : 0 < ε) : ∀ᶠ c in Mask.tiny, g.spoil c ε
  rays {Ω : M} {δ x v y l u s H : ℝ}
    (hd : 0 ≤ δ) (hok : g.spoil Ω δ)
    (hl : 0 < l) (hlu : l < u) (hx : 0 < x) (hv : K*u ≤ v) (hy : K*u ≤ y)
    (hs : 0 < s) (hs' : s < g.mass Ω u - g.mass Ω l) (hH : 0 < H) :
    ∃ R : Ray Z, g.Shines R Ω δ x v y l u s H

end Country
end OAI.NumberTheory.Langlands.LatticeModifications.Iris

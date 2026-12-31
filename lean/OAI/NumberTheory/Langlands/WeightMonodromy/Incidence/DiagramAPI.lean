module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Atlas
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route.Stars
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Upper

/-!
# Incidence theorem: conclusion in a restriction diagram

See `IncidenceLaw` (in `Atlas`), `Works` (here) and
`IncidenceTheorem` (arithmetic wrapper).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real Restr

variable {V A G L : Type}

namespace Route

variable (P : Route V L)

open Classical in
/-- Depth through which we observe vertices, at minimum, in the
standard version. Allows all sides fitting the scale. -/
def taps (v : V) : ℝ :=
  if v ∈ P.active then exp (6 * P.R) else 0

/-- Sufficient depth for the edges between a specific pair of sides.
Sometimes useful with shallower taps than `taps`. -/
def Covers (Q U : Side L) (t : V → ℝ) : Prop :=
  ∀ v ∈ P.active,
    U.highOrd P.H * exp Q.I.hi * (P.logP v * exp (-P.logP v)) ≤ t v

end Route

variable [Fintype V] {C : Ac} [Abel C]
variable (D : Diagram C V A G) (W : World V A G) (lab : G → L)
variable (P : Route V L)

/-- Concrete incidence atlas, with (possibly different) tap depths
for low and high vertices. -/
def atlas (x : A → ℝ) (a t b : V → ℝ) : Atlas L (Sb (D.box x a)) where
  low Q := vertex D W x a lab (Q.lowOrd P.d) Q t
  high U := vertex D W x a lab (U.highOrd P.H) U b
  edge := edge D W x a lab P

variable [Measured C]

section
variable (x : A → ℝ) (a t b : V → ℝ)
variable {ι κ : Type} [Fintype ι] [Fintype κ] (Q : Meshed L ι) (U : Meshed L κ)

/-- Enhanced form of a coarse square, for sparse applications.
Also captures the age prefix on the high side. -/
def GrowingSquare (ε : ℝ) : Prop :=
  let r := (len C).sb
  let A := atlas D W lab P x a t b
  ∃ E : Q.Vert → U.Vert → Sb (D.box x a),
    Square r (A.low Q) (Q.lowMass P.vol) (A.high U) (U.highMass P.vol)
      E (P.overlapWeight Q U) ε ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let Y := vertex D W x a lab (s * U.highOrd P.H) U b
      r (Finset.univ.sup Y) ≤ s * P.vol + ε ∧
      s * P.vol - ε ≤ r (Finset.univ.sup fun h =>
        Finset.univ.sup fun z => E z h ⊓ Y h)
end

variable [Fintype A]

/-- Conclusion of the incidence engine. -/
structure Works (Reg : Finset L → Prop) : Prop extends P.Regular Reg where
  routed : Routed W lab P
  upper : Upper D W lab P.R
  /-- Default tap schedule is affordable. -/
  taps : Affordable W P.R P.taps
  /-- Incidence law. -/
  incidence {x a} (hx : width x = P.H) (ha : W.degree a = P.d)
      {t b} (ht : Affordable W P.R t) (ht' : P.taps ≤ t)
      (hb : Affordable W P.R b) (hb' : P.taps ≤ b) :
    IncidenceLaw P (len C).sb (atlas D W lab P x a t b) Reg
  /-- Variant for sparse applications. No regularity assumption
  on high labels. Instead, assume regular low labels, stronger fit,
  and detection from high vertices (e.g. by interpolation at a wild place).
  Requires only tap depths sufficient for this pair. -/
  sparse {x a} (hx : width x = P.H) (ha : W.degree a = P.d)
      {ι κ : Type} [Fintype ι] [Fintype κ]
      {Q : Meshed L ι} {U : Meshed L κ}
      (hQ : P.Low Q.toSide) (hU : P.High U.toSide)
      (reg : Reg Q.S)
      (hQm : Q.Quality P.R (1 / 16)) (hUm : U.Quality P.R (1 / 16))
      (strong : P.Strong Q.toSide U.toSide)
      {t b} (ht : Affordable W P.R t) (ht' : P.Covers Q.toSide U.toSide t)
      (hb : Affordable W P.R b) (hb' : P.Covers Q.toSide U.toSide b)
      {δ : ℝ} (detect :
        P.vol - δ ≤ (len C).sb (Finset.univ.sup (vertex D W x a lab (U.highOrd P.H) U b))) :
    GrowingSquare D W lab P x a t b Q U (P.ε * P.vol + δ)

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

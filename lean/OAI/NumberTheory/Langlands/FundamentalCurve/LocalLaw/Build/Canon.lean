module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Family
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Adaptive

/-!
# Window-limit law in the ordinary price model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


open MeasureTheory Set Topology Filter

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type}

open Classical in
/-- Allowed addresses, including all nonidentity addresses for self tests. -/
def zone (z : Vec I) (i j : I) : Set D :=
  if i = j then {1}ᶜ else allowed (z i) (z j)

/-- Allowable label. -/
def Fits (z : Vec I) (p : Label D I) :=
  tsupport p.f ⊆ zone z p.i p.j

open Classical in
/-- Measures. On self edges give the deterministic extension. -/
def spectra (z : Vec I) (E : Edges D I) (i j : I) (ω : E.space) : Measure D :=
  if i = j then ENNReal.ofReal (z i) • lam.restrict {1}ᶜ else E.S i j ω

/-- Scores. -/
def value (z : Vec I) (E : Edges D I) (p : Label D I) (ω : E.space) : ℝ :=
  ∫ u, p.f u ∂(spectra z E p.i p.j ω)

variable [Fintype I]

/-- Finite-window integrand in volume units. Relative to base cost
`-∑ zᵢ xᵢ` on the box grid of negative ages `x`, the unnormalized image
gap on window `c` at cost threshold `t`. -/
def window (F : Family D) (w z : Vec I) (l : List (Label D I)) (c t : ℝ) : ℝ :=
  let B := F.raw.box w w.pos
  gap ((B.tests l).img (B.level z (t+c))) (B.level z t)

/-- The canonical law of scores in the ordinary price model.

Full-support compact outcome space, scores continuous.
The call of any sum of scores is the limit of the normalized
window measurements on the corresponding product of tests.
-/
structure Canonical (F : Family D) (z : Vec I) (E : Edges D I) : Prop where
  localOn (i j) (ω) : LocalOn (zone z i j) (spectra z E i j ω)
  integrable (p : Label D I) (h : Fits z p) (ω) :
    Integrable p.f (spectra z E p.i p.j ω)
  continuous (p : Label D I) (h : Fits z p) : Continuous (value z E p)
  integrable_window (w : Vec I) (l c) : Integrable (window F w z l c)
  call (l : List (Label D I)) (hl : ∀ p ∈ l, Fits z p) (c : ℝ) :
    Tendsto (fun w : Vec I => (∫ t, window F w z l c t) / ∏ i, w i) atTop
      (𝓝 (E.mean.expect fun ω => max (c - (l.map (fun p => value z E p ω)).sum) 0))

/-- Output of constructing the canonical law. -/
structure Realizes (F : Family D) (E : Experiments D) : Prop where
  canonical {I : Type} [Fintype I] (z : Vec I) : Canonical F z (E.atPrice z)
  ordinary : E.Ordinary
  contact : E.Contact
  branched (h : 0 < period D) : E.Branched
  adaptive : E.Adaptive

/-- Proposition interface: for any input box family there are experiments realizing it. -/
def FromCanon : Prop :=
  ∀ {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    (F : Family D), ∃ E : Experiments D, Realizes F E

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

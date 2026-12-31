module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Traffic

/-!
# Sheets of matching width and phase

Statement. Slope = minus log radius. Local lengths raw (divide by [K:ℚ]).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Real Packet Thick

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D}

variable (C : Chart A) (v : FinPlace P)

/--
Sheet interpolation for any profile occupancy. See
`PhaseData.Valid`/`PhaseFold` for width calculus.
In particular a sheet of uniform occupancy along each
circle has cost equal to its normalized mass.
-/
structure Sheets : Prop where
  rank {ν} (h : FitsCut D ν) {x} (a : Admit r D x) (c : (r.phase v).cost x ≤ rest D ν) :
    rk (C.mark ν x) = x.mass
  /-- If a sheet fits, then shrinking away from v identifies its specialization
  (image equals specialization in destination, lengths equal by rank formula). -/
  away {ν μ} (h : FitsCut D ν) (k : FitsCut D μ) (e : ν ≤ μ) (q : μ v.p = ν v.p)
      {x} (a : Admit r D x) (c : (r.phase v).cost x ≤ rest D μ) (l u) :
    (project C v ν μ l u).push (image C v ν x l u) = image C v μ x l u
  /-- A fitting sheet reads as the direct sum of pieces on mutually disjoint phases:
  this join equation plus length (by rank and mass-additivity). -/
  pieces {ν} (h : FitsCut D ν) {ι : Type} [Fintype ι] (f : ι → StepProfile K.G)
      (p : Pairwise (fun i j => (r.phase v).Apart (f i) (f j))) (a : Admit r D (∑ i, f i))
      (c : (r.phase v).cost (∑ i, f i) ≤ rest D ν) (l u) :
    image C v ν (∑ i, f i) l u = Finset.univ.sup (fun i => image C v ν (f i) l u)
  /-- If the sheet would already overfill the thinner width and has uniform
  occupancy by circle, its specialization at the old width surjects onto
  the thinner slab. No cost condition at the old width needed here. -/
  fill {ν μ} (h : FitsCut D ν) (k : FitsCut D μ) (e : ν ≤ μ) (q : μ v.p = ν v.p)
      {x} (a : Admit r D x) (p : (r.phase v).Uniform x) (t : K.d * rest D μ ≤ x.mass)
      (l u) :
    (project C v ν μ l u).push (image C v ν x l u) = ⊤

variable (r) in
/-- Width/partition facts to apply `Sheets`.
`Uniform` = occupation constant along each circle separately. -/
structure Tests : Prop where
  valid : (r.phase v).Valid
  adm {x : StepProfile K.G} {w D} : (∀ t g, x t g ≤ w) → w * logPrime r.anchor ≤ D →
    Admit r D x
  mass {x} (h : (r.phase v).Uniform x) :
    x.mass = K.d * (r.phase v).cost x
  cost {x b} (h : ∀ t row, (r.phase v).fold x t row ≤ b) :
    (r.phase v).cost x ≤ b * paperA r v
  short {x w a} (h : (x : StepProfile K.G).support ≤ Band.Ico a (a + (r.phase v).L))
      (t : ∀ s g, x s g ≤ w) :
    (r.phase v).cost x ≤ w * (r.phase v).L
  /-- Disjoint by slope and inertia row in one period ⇒ disjoint by phase. -/
  apart {x y : StepProfile K.G} {a} (hx : x.support ≤ Band.Ico a (a + (r.phase v).L))
      (hy : y.support ≤ Band.Ico a (a + (r.phase v).L))
      (h : ∀ s g j, (r.phase v).row g = (r.phase v).row j → x s g = 0 ∨ y s j = 0) :
    (r.phase v).Apart x y

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Basics

/-!
# Wild contact (MS07 wild-contact, two:a:collision): statement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Real Packet Thick

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D}

variable (C : Chart A) (v : FinPlace P)

def twig {G : Type} (X : Stack G) (g : G) : Stack G := { X with labels := {g} }

/-- Addition from separate label jets to the whole stack jet.
The image of this addition is the join of the separate jets. -/
def Addition : Prop :=
  ∀ {ν : Digits} (X : Stack K.G) (w l u : ℝ),
    FitsCut D ν → X.Valid (r.phase v) (1/10) → 0 < w → l ≤ u →
    let b := X.total w
    b * logPrime r.anchor ≤ D → b * paperA r v ≤ rest D ν →
    let h := u - l
    let rawMass := b * (X.r - X.l)
    let each g := jet C v ν (twig X g).band w l u
    let dest := jet C v ν X.band w l u
    let image := X.labels.sup each
    let loss := rk dest - rk image
    let c := (r.phase v).contact
    let d g := ∑ j ∈ X.labels, c g j
    let pairs := (∑ g ∈ X.labels, d g) / 2
    let bound := w^2 * (exp X.r - exp X.l) * pairs
    let deep := ∀ g ∈ X.labels, ∀ j ∈ X.labels, w * exp X.r * (d g + c g j) ≤ h
    let logRD := log (NumberField.rootDiscr K)
    image ≤ dest ∧
    rk dest = rawMass * h ∧
    ∑ g ∈ X.labels, rk (each g) = rk dest ∧
    loss ≤ bound ∧
    (deep → loss = bound) ∧
    bound ≤ rawMass * w * exp X.r / 2 * logRD ∧
    (w * exp X.r * (2 * logRD) ≤ h → deep)

/-- Changing the cut at p by a. For loss one may subtract length
of image from source (kernel loss) or destination (cokernel loss);
the two are equal. -/
def Change : Prop :=
  ∀ {ν : Digits} (X : Stack K.G) (w a l u : ℝ),
    FitsCut D ν → X.Valid (r.phase v) (1/10) → 0 < w → 0 ≤ a → l ≤ u →
    let b := X.total w
    let B := b + a / paperA r v
    B * logPrime r.anchor ≤ D → B * paperA r v ≤ rest D ν →
    let h := u - l
    let rawMass := b * (X.r - X.l)
    let ν' := ν + Finsupp.single v.p a
    let source := jet C v ν X.band w l u
    let dest := jet C v ν' X.band w l u
    let image := (project C v ν ν' l u).push source
    let loss := rk source - rk image
    let bound := b * a * (exp X.r - exp X.l)
    FitsCut D ν' ∧ image ≤ dest ∧
    rk source = rawMass * h ∧ rk dest = rk source ∧
    loss ≤ bound ∧
    ((b * paperA r v + a) * exp X.r ≤ h → loss = bound) ∧
    bound ≤ rawMass * a * exp X.r

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

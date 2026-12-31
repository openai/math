module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Basics

/-!
# Projection calculus for the wild-contact setting

Additional contextual facts, besides the raw AR and Chart.Law fields.
AR.Basic contains elementary calculus, e.g. monotonicity of specialization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Real Packet Thick

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D}

variable (C : Chart A) (v : FinPlace P)

open scoped Ac

/-- Projection, generic fiber. -/
abbrev projectG (ν μ : Digits) := A.ar.gen.map (C.proj ν μ)

/-- Specialized order reading in a slab at cut ν.
For an interval mask profile this specializes to `jet` (definitionally). -/
abbrev image (ν : Digits) (x : StepProfile K.G) (l u : ℝ) :=
  A.ar.sp v (C.mark ν x) l u

/-- Laws of passage to narrower rows; used in conjunction with `Chart.Law`. -/
structure Traffic : Prop where
  flat : A.ar.Flat
  single {ν} (h : FitsCut D ν) (q a) :
    C.digits ν (Finsupp.single q a) = C.digit ν q a
  mono {ν} (h : FitsCut D ν) {x y} (hy : Admit r D y) (e : x ≤ y) :
    C.mark ν x ≤ C.mark ν y
  self {ν} (h : FitsCut D ν) :
    projectG C ν ν = aid _
  comp {ν μ κ} (h : FitsCut D ν) (k : FitsCut D μ) (m : FitsCut D κ)
      (a : ν ≤ μ) (b : μ ≤ κ) :
    projectG C ν μ ≫ₐ projectG C μ κ = projectG C ν κ
  degree {ν μ} (h : FitsCut D ν) (k : FitsCut D μ) (e : ν ≤ μ) (U) :
    A.ar.d _ ((projectG C ν μ).pull U) = A.ar.d _ U
  identity {ν} (h : FitsCut D ν) (v l u) :
    project C v ν ν l u = aid _
  path {ν μ κ} (h : FitsCut D ν) (k : FitsCut D μ) (m : FitsCut D κ)
      (a : ν ≤ μ) (b : μ ≤ κ) (v l u) :
    project C v ν μ l u ≫ₐ project C v μ κ l u = project C v ν κ l u
  strict {ν μ} (h : FitsCut D ν) (k : FitsCut D μ) (e : ν ≤ μ) (v l u) :
    (project C v ν μ l u).Epic ∧
      (project C v ν μ l u).ker = A.ar.sp v (C.digits ν (μ - ν)) l u
  lands {ν μ} (h : FitsCut D ν) (k : FitsCut D μ) (e : ν ≤ μ) (x v l u) :
    (project C v ν μ l u).push (image C v ν x l u) ≤ image C v μ x l u
  /-- In particular if q-cut is unchanged, image of specializing q-digit a
  equals specializing q-digit a, isomorphic (by length) when a fits in both rows. -/
  digit {ν μ} (h : FitsCut D ν) (k : FitsCut D μ) (e : ν ≤ μ) (q a v l u) :
    (project C v ν μ l u).push (A.ar.sp v (C.digit ν q a) l u) =
      A.ar.sp v (C.digit μ q (a - (μ q - ν q))) l u

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

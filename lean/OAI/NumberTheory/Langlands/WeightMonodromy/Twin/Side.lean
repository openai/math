module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Model
public import OAI.NumberTheory.Langlands.IntegralAction
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.J
public import OAI.NumberTheory.Langlands.WDSize

/-! The two colors. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
open _root_.NumberField _root_.Filter Polynomial

structure Side (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] where
  v : FinPlace E
  R : Rows (AbsGal F) v.Comp

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

namespace Side

variable (s : Side F E)

abbrev K := s.v.Comp
abbrev ι := s.R.ι
abbrev put : 𝓞 E →+* integers s.K := algebraMap _ _

def play (p : Polynomial (𝓞 E)) : Polynomial s.K :=
  (p.map s.put).map (algebraMap (integers s.K) s.K)

def reads (x : FinPlace F) (y : E) : Prop :=
  algebraMap E s.K (y : E) = s.R.coeff x.aFrob

end Side

variable {s t : Side F E}

structure Hit (s t : Side F E) (C β : ℝ) (x : FinPlace F) : Prop where
  left : s.R.rep.UnramifiedAt x
  right : t.R.rep.UnramifiedAt x
  sample : ∃ y : E, s.reads x y ∧ t.reads x y ∧
    Clears y (C * (x.q : ℝ) ^ β)

lemma Hit.symm {C β x} (h : Hit s t C β x) : Hit t s C β x :=
  let ⟨y, hy, hy', he⟩ := h.sample
  ⟨h.right, h.left, y, hy', hy, he⟩

structure Challenge (s t : Side F E) (T : Set (FinPlace F)) (l : Filter (FinPlace F)) : Prop where
  ne : s.v ≠ t.v
  left : Vertical.Fit s.R T
  right : Vertical.Fit t.R T
  hit : ∃ C β : ℝ, 0 < C ∧ 0 ≤ β ∧ ∀ᶠ x in l, Hit s t C β x

lemma Challenge.symm {T l} (h : Challenge s t T l) : Challenge t s T l :=
  let ⟨C, β, hC, hβ, he⟩ := h.hit
  ⟨h.ne.symm, h.right, h.left, C, β, hC, hβ, he.mono fun _ => Hit.symm⟩

open Model

def Side.center (s : Side F E) (v : FinPlace F) (p : Polynomial (𝓞 E)) :
    cube (double s.R.rep) :=
  Model.center s.R.rep v.aFrob (s.play p)

def Side.rank (s : Side F E) (v : FinPlace F) (p : Polynomial (𝓞 E)) : ℕ :=
  s.R.rep.testRank v.aFrob (s.play p)

/-- Internal separators for the twin comparisons. -/
structure Goal : Prop where
  single {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      {s t : Side F E} {v : FinPlace F} {S u}
      (h : Challenge s t {v} (cofinite ⊓ 𝓟 S)) (hs : SampleSet S u)
      (p : Polynomial (𝓞 E)) :
      s.rank v p = t.rank v p
  multi {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      {s t : Side F E} {v w : FinPlace F}
      (h : Challenge s t {v,w} (degreeOne F)) (p q : Polynomial (𝓞 E)) :
      dist (s.center v p) (s.center w q) = dist (t.center v p) (t.center w q)

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin

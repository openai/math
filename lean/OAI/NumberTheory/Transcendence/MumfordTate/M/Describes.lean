module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Specialize
public import OAI.NumberTheory.Transcendence.MumfordTate.M.WalkBasis
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period

/-! # Specification of periods in the family -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Setup

open Betti Curves

variable (S : Setup)

abbrev AffFrame := S.C.AffBasis S.r S.indices
abbrev ComparisonData := Periods S.base S.indices

abbrev Frames {K : Type} [Field K] [Algebra ℚ K] (s : K →+* ℂ) (x : K) :=
  (S.atPt x).Frames s S.r S.indices

variable [StiffGeometry]

/-- The matrix function A gives comparison in the transported Betti basis
and the de Rham basis coming from a frame on the affine chart. -/
def Describes (e : S.AffFrame) (A : S.ComparisonData) : Prop :=
  ∀ {K : Type} [Field K] [Algebra ℚ K] {s : K →+* ℂ} {x : K} {z : S.base.plane}
    (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z),
    ∃ r : S.Frames s x, r.b = S.atBasis s x hx γ ∧
      (∀ i, r.d i = S.specialize x (S.on_point hx) (e i)) ∧ r.period = A γ

namespace Describes

variable {S} {e : S.AffFrame} {A : S.ComparisonData} (h : S.Describes e A)
variable {K : Type} [Field K] [Algebra ℚ K] {s : K →+* ℂ} {x : K} {z : S.base.plane}
variable (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z)

def frames : S.Frames s x := (h hx γ).choose

lemma frames_b : (h.frames hx γ).b = S.atBasis s x hx γ :=
  (h hx γ).choose_spec.1

lemma frames_d (i) :
    (h.frames hx γ).d i = S.specialize x (S.on_point hx) (e i) :=
  (h hx γ).choose_spec.2.1 i

lemma frames_period : (h.frames hx γ).period = A γ :=
  (h hx γ).choose_spec.2.2

abbrev here := h.frames S.based (.refl _)

lemma here_b : h.here.b = S.b := (h.frames_b ..).trans S.atBasis_refl

lemma here_period : h.here.period = A.base := h.frames_period ..

end Describes
end OAI.NumberTheory.Transcendence.MumfordTate.M.Setup

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Local
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore

/-!
# Global-local jet law at a profile
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands

open ArithmeticIntersections

variable {R : Arith} {A S : R.Bundle} {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The active input must be horizontal. -/
def Input.OK (s : Sample P G) : Input A G → Prop
  | .fixed _ => True
  | .jet Y => s.Core A Y
  | .step _ => True

/-- Generic interpretation. Here `F` is the filtration by vanishing
profiles; `J` gives jets at the profile `f`. All outputs contain
the denominator (cylinder of `F f`). -/
def Input.globalCut (F : Profile G → S.Cut) (f : Profile G)
    (J : A.Cut → (A.tensor S).Cut) : Input A G → (A.tensor S).Cut
  | .fixed X => (tRight S.gen).sub X ⊔ (tLeft A.gen).sub (F f)
  | .jet Y => J Y
  | .step g => (tLeft A.gen).sub (F (f ⊓ g))

/-- Local interpretation at s and γ. -/
abbrev Input.localProbe (s : Sample P G) (γ : ReturnGerm P) :
    Input A G → TimeGroup G → Probe A :=
  Input.probe (s.act A) (γ.theta s)

/-- The law at profile `f` and germ `γ`, for coefficient bundle `A`.
Codimensions of lattice expressions on the generic port are the tape
multiplier times integrated local colengths of the corresponding
expressions at the germ. -/
def Law (s : Sample P G) (γ : ReturnGerm P) (r : ℝ) (F : Profile G → S.Cut)
    (f : Profile G) (J : A.Cut → (A.tensor S).Cut) : Prop :=
  ∀ {ι : Type} (e : LatExpr ι) (X : ι → Input A G), (∀ i, (X i).OK s) →
    gap ⊤ (e.eval fun i => (X i).globalCut F f J) =
      r * total γ f e (fun i => (X i).localProbe s γ)

section

variable {ι κ : Type*}

theorem colen_map (γ : ReturnGerm P) (b : ℝ) (e : LatExpr ι) (u : ι → κ)
    (X : κ → Probe A) :
    colen γ b (e.map u) X = colen γ b e (X ∘ u) := by
  unfold colen
  rw [LatExpr.eval_map]
  rfl

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem density_map (γ : ReturnGerm P) (f : Profile G) (e : LatExpr ι) (u : ι → κ)
    (X : κ → TimeGroup G → Probe A) :
    density γ f (e.map u) X = density γ f e (X ∘ u) := by
  unfold density
  simp only [colen_map, Function.comp_def]

theorem total_map (γ : ReturnGerm P) (f : Profile G) (e : LatExpr ι) (u : ι → κ)
    (X : κ → TimeGroup G → Probe A) :
    total γ f (e.map u) X = total γ f e (X ∘ u) := by
  simp only [total, density_map]

variable {s : Sample P G} {γ : ReturnGerm P} {r : ℝ} {F : Profile G → S.Cut}
  {f : Profile G} {J : A.Cut → (A.tensor S).Cut}

theorem law_aux
    (h : ∀ {ι : Type} [Finite ι] (e : LatExpr ι) (X : ι → Input A G),
      (∀ i, (X i).OK s) →
      gap ⊤ (e.eval fun i => (X i).globalCut F f J) =
        r * total γ f e (fun i => (X i).localProbe s γ))
    (e : LatExpr κ) (X : κ → Input A G) (ok : ∀ i, (X i).OK s) :
    gap ⊤ (e.eval fun i => (X i).globalCut F f J) =
      r * total γ f e (fun i => (X i).localProbe s γ) := by
  obtain ⟨ι, _, d, u, rfl⟩ := e.exists_finite
  rw [LatExpr.eval_map, total_map]
  exact h d (X ∘ u) (fun _ => ok _)

theorem Law.apply (h : Law s γ r F f J) (e : LatExpr κ)
    (X : κ → Input A G) (ok : ∀ i, (X i).OK s) :
    gap ⊤ (e.eval fun i => (X i).globalCut F f J) =
      r * total γ f e (fun i => (X i).localProbe s γ) :=
  law_aux (fun e X => h e X) e X ok

end

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

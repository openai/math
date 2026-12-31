module

public import OAI.NumberTheory.Langlands.LocalRecipe.Cat

/-!
# Law of evaluations (API)

For `R : LocalRecipe U C`, evaluations on the limiting category are
defined from the joint weak limit of evaluated lengths, as in Paper 1
(cross-reference: calculus:localmodel). We use only evaluations in
the support of that law.

The `LocalLimitsKit` assumption provides this data. In particular for
each limit evaluation we can enlarge the index set and pick individual
stage evaluations so that *all* objects recover the desired length;
we can avoid every event with probability tending to zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter MeasureTheory Depths
open scoped Ac Topology ENNReal

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable [Serre.Available.{max u v}]

namespace LocalRecipe

variable (R : LocalRecipe U C)

/-- Sampling from stage evaluation spaces. -/
structure Reader where
  v : UFrame (Σ i, Eval (C i))
  over : Tendsto Sigma.fst v.f U.f
  sees (P : ∀ i, Eval (C i) → Prop) :
    Tendsto (fun i => R.law i {e | ¬ P i e}) U.f (𝓝 0) →
      ∀ᶠ j in v.f, P j.1 j.2

variable {R}

namespace Reader

@[instance_reducible]
def proj (A : R.Reader) : A.v.Reindex U := ⟨Sigma.fst,A.over⟩

omit [Serre.Available] in
instance (A : R.Reader) [U.CI] : A.v.CI := A.proj.ci

omit [Serre.Available] in
theorem ae (A : R.Reader) (P : ∀ i, Eval (C i) → Prop)
    (h : ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, P i e) : ∀ᶠ j in A.v.f, P j.1 j.2 :=
  A.sees P (tendsto_const_nhds.congr' (h.mono fun _ hi => (ae_iff.mp hi).symm))

/-- Convergence of lengths along this selection. -/
def Reads (A : R.Reader) (ℓ : Length R.cat ℝ) : Prop :=
  ∀ X : R.cat, Tendsto (fun j => R.scale j.1 j.2 (X.rep j.1)) A.v.f (𝓝 (ℓ X))

end Reader

variable (R)

/-- The required joint weak convergence; tests use finite lists. -/
def Joint [LocalCore R.cat] : Prop :=
  ∀ (n : ℕ) (X : Fin n → R.cat) (f : (Fin n → ℝ) → ℝ), Continuous f →
    Tendsto (fun i => ∫ e, f (fun k => R.scale i e ((X k).rep i)) ∂R.law i) U.f
      (𝓝 (∫ e, f (fun k => evlen e (X k)) ∂evalLaw R.cat))

/-- Passage of profile products, allowing either tensor and also
individual coincidences of profiles. -/
def HasProducts [LocalCore R.cat] : Prop :=
  ∀ (X Y Z : R.cat),
    (∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, ∀ t, (evlen e).profile (Z.rep i) t =
      (evlen e).profile (X.rep i) t * (evlen e).profile (Y.rep i) t) →
    ∀ (e : Eval R.cat) (t : ℝ), (evlen e).profile Z t =
      (evlen e).profile X t * (evlen e).profile Y t

structure Law where
  [core : LocalCore R.cat]
  joint : R.Joint
  products : R.HasProducts
  sep (e e' : Eval R.cat) : (∀ X, evlen e X = evlen e' X) → e = e'
  witness (e : Eval R.cat) : ∃ A : R.Reader, A.Reads (evlen e)

end LocalRecipe

/-- Existence of the limiting evaluation space and laws. -/
class LocalLimitsKit : Prop where
  exists_law {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LocalCore (C i)] [Serre.Available.{max u v}]
    (R : LocalRecipe U C) : Nonempty R.Law

namespace LocalRecipe

variable (R : LocalRecipe U C)
variable [LocalLimitsKit.{u,v}]

def baking : R.Law :=
  Classical.choice (LocalLimitsKit.exists_law R)

instance : LocalCore R.plan.cat :=
  R.baking.core

theorem joint : R.Joint :=
  R.baking.joint

theorem products : R.HasProducts :=
  R.baking.products

theorem eval_ext {e e' : Eval R.cat} (h : ∀ X, evlen e X = evlen e' X) :
    e = e' :=
  R.baking.sep _ _ h

theorem exists_reader (e : Eval R.cat) : ∃ A : R.Reader, A.Reads (evlen e) :=
  R.baking.witness e

theorem evlen_of_ae (e : Eval R.cat) (X : R.cat) (z : I → ℝ)
    (h : ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, R.scale i e (X.rep i) = z i)
    {l : ℝ} (hl : Tendsto z U.f (𝓝 l)) :
    evlen e X = l := by
  obtain ⟨A,hA⟩ := R.exists_reader e
  refine tendsto_nhds_unique ((hA X).congr' ?_) (hl.comp A.over)
  exact A.ae _ h

variable (p : ∀ i, Eval (C i))

theorem evlen_atPoint (e : Eval (R.atPoint p).cat) (X : (R.atPoint p).cat) :
    evlen e X = len (R.atPoint p).cat X := by
  refine (R.atPoint p).evlen_of_ae e X _ ?_ ((R.atPoint p).transfers X)
  refine Eventually.of_forall fun i => ?_
  rw [atPoint_mean]
  change ∀ᵐ e ∂Measure.dirac (p i), R.scale i e (X.rep i) = _
  simp

theorem subsingleton_atPoint : Subsingleton (Eval (R.atPoint p).cat) :=
  ⟨fun _ _ => (R.atPoint p).eval_ext fun X => by rw [evlen_atPoint, evlen_atPoint]⟩

end OAI.NumberTheory.Langlands.LocalRecipe

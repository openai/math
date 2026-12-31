module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian linear spaces

For reasoning about joint Gaussian laws we use a submodule of real-valued random variables,
all centered Gaussian. The bundled variables allow linear operations and covariance
calculations without side conditions; the same space can serve many different finite
families of variables.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Centered Gaussian subspace. -/
structure GSpace (μ : Measure Ω) where
  space : Submodule ℝ (Ω → ℝ)
  measurable : ∀ X ∈ space, Measurable X
  map_eq : ∀ X ∈ space, μ.map X = gaussianReal 0 (∫ ω, X ω * X ω ∂μ).toNNReal

/-- Jointly centered Gaussian family. Measurability included. -/
def Joint {ι : Type*} (μ : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  ∃ G : GSpace μ, ∀ i, X i ∈ G.space

namespace GSpace

/-- Bundled centered Gaussian variable. -/
def Var (G : GSpace μ) := ↥G.space

variable {G : GSpace μ}

instance : FunLike G.Var Ω ℝ where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

instance : AddCommGroup G.Var := inferInstanceAs (AddCommGroup ↥G.space)
instance : Module ℝ G.Var := inferInstanceAs (Module ℝ ↥G.space)

def mkVar (G : GSpace μ) (X : Ω → ℝ) (h : X ∈ G.space) : G.Var := ⟨X, h⟩

@[simp] lemma mkVar_apply (X : Ω → ℝ) (h : X ∈ G.space) (ω) :
    G.mkVar X h ω = X ω := rfl

namespace Var

variable (X Y : G.Var)

@[ext] lemma ext (h : ∀ ω, X ω = Y ω) : X = Y :=
  DFunLike.ext _ _ h

lemma mem : (X : Ω → ℝ) ∈ G.space := X.2

@[fun_prop] lemma measurable : Measurable X :=
  G.measurable _ X.mem

@[simp] lemma zero_apply (ω) : (0 : G.Var) ω = 0 := rfl
@[simp] lemma add_apply (ω) : (X + Y) ω = X ω + Y ω := rfl
@[simp] lemma sub_apply (ω) : (X - Y) ω = X ω - Y ω := rfl
@[simp] lemma neg_apply (ω) : (-X) ω = -X ω := rfl
@[simp] lemma smul_apply (r : ℝ) (ω) : (r • X) ω = r * X ω := rfl

def eval (ω : Ω) : G.Var →ₗ[ℝ] ℝ where
  toFun X := X ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → G.Var) (ω) :
    (∑ i ∈ s, f i) ω = ∑ i ∈ s, f i ω :=
  map_sum (eval ω) f s

/-- Covariance. -/
def cov : ℝ := ∫ ω, X ω * Y ω ∂μ

lemma law : μ.map X = gaussianReal 0 (X.cov X).toNNReal :=
  G.map_eq _ X.mem

end Var
end GSpace

end OAI.NumberTheory.Langlands.Search

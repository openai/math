module

public import OAI.NumberTheory.Langlands.RS.Vacuum
public import OAI.NumberTheory.Langlands.MGL.Two
public import OAI.NumberTheory.Langlands.DetNorm
public import OAI.NumberTheory.Langlands.AutoFamily.AutoModel
public import OAI.NumberTheory.Langlands.HilbRep.SmoothTensor
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import OAI.NumberTheory.Langlands.HilbRep.SmoothAction

/-!
# Evaluation data for binary induction

For lower induced fibers, evaluation at identity targets the tensor of
the two inducing fibers. Here it is enough to have some space receiving
the "join" of each pair of input vectors. Capture just the action coverage
we need: equivariance into that space, with the correct action on joins.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RS.Binary

open MGL Filter

structure Target (U V : Type) where
  Vectors : Type
  [group : AddCommGroup Vectors]
  [moduleV : Module ℂ Vectors]
  [top : TopologicalSpace Vectors]
  join : U → V → Vectors

attribute [instance] Target.group Target.moduleV Target.top

variable {a b : ℕ}

abbrev blocks (a b : ℕ) := Blocks.bin a b rfl

section General
variable {R : Type} [CommRing R]

abbrev par (a b : ℕ) (R : Type) [CommRing R] := (blocks a b).lower R

def first (p : par a b R) : MGL a R := (blocks a b).lowerProj p false
def second (p : par a b R) : MGL b R := (blocks a b).lowerProj p true

def weight [TopologicalSpace R] [UnitVol R] (z : ℝ) (p : par a b R) : ℝ :=
  (detNorm (first p)) ^ (-z)

end General

section Local
variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable (P : Fiber (MGL a K)) (Q : Fiber (MGL b K)) (T : Target P.V Q.V)
  (z : ℝ) (A : Fiber (MGL (a+b) K))

def Fixed (x : P.V) : Prop := ∀ k ∈ maxK a K, P.act k x = x

structure IsEvaluation (E : A.V →L[ℂ] T.Vectors) : Prop where
  continuous : Continuous fun p : MGL (a+b) K × A.V => A.act p.1 p.2
  discrete [IsUltrametricDist K] : DiscreteTopology A.V
  equivariant (p : par a b K) :
    ∃ L : T.Vectors →L[ℂ] T.Vectors,
      (∀ x, E (A.act p.1 x) = L (E x)) ∧
      ∀ u w, L (T.join u w) =
        (weight z p : ℂ) • T.join (P.act (first p) u) (Q.act (second p) w)
  lift (u w) : ∃ x, E x = T.join u w
  lift_fixed [IsUltrametricDist K] {u w} :
    Fixed P u → Fixed Q w → ∃ x, Fixed A x ∧ E x = T.join u w
  cutoffs (U : Set (MGL (a+b) K)) : IsOpen U →
    (∀ (p : par a b K) g, g ∈ U → p.1 * g ∈ U) →
    ∀ g₀ ∈ U,
    ∃ t : MGL (a+b) K → ℝ, Continuous t ∧
      (∀ (p : par a b K) g, t (p.1 * g) = t g) ∧
      (∀ g, t g ≠ 0 → g ∈ U) ∧ t g₀ ≠ 0 ∧
      ∀ x, ∃ y, ∀ g, E (A.act g y) = (t g : ℂ) • E (A.act g x)

def Evaluates : Prop := ∃ E, IsEvaluation P Q T z A E

end Local

variable {F : Type} [Field F] [NumberField F]
variable (P : Family a F) (Q : Family b F)

abbrev Targets := ∀ v, Target (P v).V (Q v).V

variable {P Q}

def Targets.join (T : Targets P Q) (u : P.Vec) (w : Q.Vec) (v) :=
  (T v).join (u v) (w v)

structure Total (T : Targets P Q) : Prop where
  dense (v) :
    Dense (Submodule.span ℂ (Set.range (Function.uncurry (T v).join)) : Set (T v).Vectors)
  discrete (v) : DiscreteTopology (T (.finite v)).Vectors

abbrev Targets.Vec (T : Targets P Q) := ∀ v, (T v).Vectors

theorem Total.ext {T : Targets P Q} (h : Total T) {u₀ : P.Vec} {w₀ : Q.Vec}
    {f g : T.Vec → ℂ} (hf : IsForm f) (hg : IsForm g)
    (he : ∀ u w, Admits u₀ u → Admits w₀ w → f (T.join u w) = g (T.join u w))
    {y} (hy : Admits (T.join u₀ w₀) y) :
    f y = g y := by
  let := h.discrete
  refine IsForm.ext_of_total _ (fun v => (u₀ v, w₀ v)) h.dense hf hg ?_ y hy
  intro x hx
  exact he (fun v => (x v).1) (fun v => (x v).2)
    (hx.mono fun v => congrArg Prod.fst) (hx.mono fun v => congrArg Prod.snd)

structure Evaluation (T : Targets P Q) (z : ℝ) (A : Family (a+b) F) where
  loc (v) : (A v).V →L[ℂ] (T v).Vectors
  good (v) : IsEvaluation (P v) (Q v) (T v) z (A v) (loc v)

namespace Evaluation

variable {T : Targets P Q} {z : ℝ} {A : Family (a+b) F} (E : Evaluation T z A)

def eval (x : A.Vec) : T.Vec := fun v => E.loc v (x v)

include E in
theorem act : A.ContinuousAct :=
  ⟨fun v => (E.good v).continuous, fun _ => (E.good _).discrete⟩

theorem admits {x₀ x} (hx : Admits x₀ x) : Admits (E.eval x₀) (E.eval x) :=
  hx.mono fun v => congrArg (E.loc v)

theorem vacuum {u w} (hu : P.IsVacuum u) (hw : Q.IsVacuum w) :
    ∃ x, A.IsVacuum x ∧ E.eval x = T.join u w := by
  have lift (v) : ∃ x, E.loc v x = T.join u w v ∧
      (IsUltrametricDist v.Comp → Fixed (P v) (u v) → Fixed (Q v) (w v) → Fixed (A v) x) := by
    by_cases h : IsUltrametricDist v.Comp ∧ Fixed (P v) (u v) ∧ Fixed (Q v) (w v)
    · have := h.1
      obtain ⟨x, hx, e⟩ := (E.good v).lift_fixed h.2.1 h.2.2
      exact ⟨x, e, fun _ _ _ => hx⟩
    · obtain ⟨x, e⟩ := (E.good v).lift (u v) (w v)
      exact ⟨x, e, fun h₁ h₂ h₃ => (h ⟨h₁,h₂,h₃⟩).elim⟩
  choose x he hf using lift
  refine ⟨x, ?_, funext he⟩
  have : ∀ᶠ v : Place F in cofinite, IsUltrametricDist v.Comp :=
    Place.eventually_iff_finite.mpr (.of_forall fun _ => inferInstance)
  exact ((this.and hu).and hw).mono fun v ⟨⟨hi,h₁⟩,h₂⟩ => hf v hi h₁ h₂

end Evaluation
end OAI.NumberTheory.Langlands.RS.Binary
end
end

/-! The canonical target pairings for binary packets. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RS.Binary

variable {a b : ℕ} {K : Type} [NontriviallyNormedField K]

abbrev bin {V : Bool → Sort*} (x : V false) (y : V true) : ∀ i, V i
  | false => x
  | true => y

section Arch

abbrev archPair (P : HilbRep (MGL a K)) (Q : HilbRep (MGL b K)) :
    ∀ i, HilbRep (MGL ((blocks a b).size i) K) := bin P Q

open HilbRep

variable [LocalFld K] [IsArch K] (P : HilbRep (MGL a K)) (Q : HilbRep (MGL b K))

abbrev archTarget : Target P.Smooth Q.Smooth where
  Vectors := (tensor (archPair P Q)).Smooth
  join x y := smoothTensorPure (archPair P Q) (bin x y)

theorem archTarget_dense :
    Dense (Submodule.span ℂ (Set.range (Function.uncurry (archTarget P Q).join)) :
      Set (archTarget P Q).Vectors) := by
  refine (dense_smoothTensorPure (archPair P Q)).mono (Submodule.span_mono ?_)
  rintro _ ⟨x, rfl⟩
  refine ⟨(x false, x true), ?_⟩
  exact congrArg (smoothTensorPure (archPair P Q)) (funext fun i => by cases i <;> rfl)

end Arch

section Finite

open TensorProduct

variable (U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

def algTarget : Target U V where
  Vectors := U ⊗[ℂ] V
  top := ⊥
  join x y := x ⊗ₜ[ℂ] y

theorem algTarget_span :
    Submodule.span ℂ (Set.range (Function.uncurry (algTarget U V).join)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  change U ⊗[ℂ] V at x
  induction x with
  | tmul u v => exact Submodule.subset_span ⟨(u,v), rfl⟩
  | add x y hx hy => exact Submodule.add_mem _ hx hy

theorem algTarget_discrete : DiscreteTopology (algTarget U V).Vectors := ⟨rfl⟩

end Finite

variable {F : Type} [Field F] [NumberField F]
    (π : AutoFamily F a) (σ : AutoFamily F b)

def standardTargets : Targets π.toFamily σ.toFamily
  | .finite _ => algTarget _ _
  | .infinite _ => archTarget (π _).rep (σ _).rep

theorem total_standardTargets : Total (standardTargets π σ) where
  dense
    | .finite v => by
      rw [standardTargets, algTarget_span]
      exact dense_univ
    | .infinite _ => archTarget_dense _ _
  discrete _ := algTarget_discrete _ _

end OAI.NumberTheory.Langlands.RS.Binary

namespace OAI.NumberTheory.Langlands

open Filter Topology RS

theorem SmRep.fiber_continuous {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (π : SmRep G) :
    Continuous fun p : G × π.fiber.V => π.fiber.act p.1 p.2 := by
  let := π.fiber_discrete
  apply continuous_prod_of_discrete_right.mpr
  intro v
  rw [continuous_iff_continuousAt]
  intro g
  have h : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    simpa using! ((continuous_const (y := g⁻¹)).mul continuous_id').tendsto g
  apply tendsto_const_nhds.congr'
  filter_upwards [h.eventually (π.smooth v)] with x hx
  exact (congrArg (π.ρ g) hx).symm.trans (by
    change π.ρ _ (π.ρ _ v) = π.ρ x v
    erw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left])

theorem AutoFamily.continuousAct {F : Type} [Field F] [NumberField F]
    {n : ℕ} (π : AutoFamily F n) : π.toFamily.ContinuousAct where
  continuous
    | .finite _ => SmRep.fiber_continuous _
    | .infinite v => (π (.infinite v)).rep.continuous_sρ_apply continuous_fst continuous_snd
  discrete _ := SmRep.fiber_discrete _

end OAI.NumberTheory.Langlands

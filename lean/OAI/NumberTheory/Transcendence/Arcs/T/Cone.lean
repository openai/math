module

public import OAI.NumberTheory.Transcendence.Shared.SL2Defs
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Cones of marked surfaces

Interface separating the surface constructions from the orbit theorem.
A `T.Cone` packages

* `X`, the space of all marked surfaces of a given profile (arbitrary
  positive area);
* the change-of-marking group `Γ`, with a fine-marking subgroup
  (`fine`, to pass to a smooth finite cover); and
* marked periods `p`, area, AGY norm `N`, and group actions.

To represent **actual translation surfaces**, an instance of `Cone` has
to be accompanied by its identification data (including what exactly
constitutes the marking). See the comparator.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.T

open OAI.NumberTheory.Transcendence.SL2 Matrix

local notation "Radius" => {x : ℝ // 0 < x}

/-- Bundle of data of a marked cone (see module docstring). -/
structure Cone where
  ι : Type
  X : Type
  Γ : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  [top : TopologicalSpace X]
  [meas : MeasurableSpace X]
  [borel : BorelSpace X]
  [t2 : T2Space X]
  [sc : SecondCountableTopology X]
  [grp : Group Γ]
  [ct : Countable Γ]
  [mark : MulAction Γ X]
  [scale : MulAction Radius X]
  [actSL : MulAction G X]
  [mc : ContinuousConstSMul Γ X]
  [rc : ContinuousSMul Radius X]
  [gc : ContinuousSMul G X]
  [comm_mr : SMulCommClass Γ Radius X]
  [comm_mg : SMulCommClass Γ G X]
  [comm_rg : SMulCommClass Radius G X]
  [properly_discontinuous : ProperlyDiscontinuousSMul Γ X]
  fine : Subgroup Γ
  [normal : fine.Normal]
  [finite_index : fine.FiniteIndex]
  free : ∀ γ ∈ fine, ∀ x : X, γ • x = x → γ = 1

  p : X → (ι → ℂ)
  ρ : Γ →* Matrix ι ι ℂ
  p_mark : ∀ (γ : Γ) x, p (γ • x) = ρ γ *ᵥ p x
  p_act : ∀ (g : G) x, p (g • x) = SL2.act g ∘ p x
  p_scale : ∀ (r : Radius) x, p (r • x) = (r : ℝ) • p x
  p_local : IsLocalHomeomorph p

  area : X → ℝ
  area_pos : ∀ x, 0 < area x
  area_mark : ∀ (γ : Γ) x, area (γ • x) = area x
  area_act : ∀ (g : G) x, area (g • x) = area x
  area_scale : ∀ (r : Radius) x, area (r • x) = (r : ℝ)^2 * area x
  area_continuous : Continuous area

  N : X → (ι → ℂ) → ℝ
  N_pos : ∀ x v, v ≠ 0 → 0 < N x v
  N_add_le : ∀ x v w, N x (v + w) ≤ N x v + N x w
  N_smul : ∀ x (c : ℂ) v, N x (c • v) = ‖c‖ * N x v
  N_continuous : Continuous (Function.uncurry N)
  N_mark : ∀ (γ : Γ) x v, N (γ • x) (ρ γ *ᵥ v) = N x v
  N_act : ∀ (g : G) x v, N (g • x) v ≤ stretch g * N x v
  N_map : ∀ x (A : ℂ →L[ℝ] ℂ) v, N x (A ∘ v) ≤ ‖A‖ * N x v
  N_p : ∀ x, N x (p x) ≤ 1
  N_scale : ∀ (r : Radius) x v, N (r • x) v = (r : ℝ)⁻¹ * N x v

namespace Cone

attribute [instance] fintype decEq top meas borel t2 sc grp ct mark scale actSL mc rc gc
  comm_mr comm_mg comm_rg properly_discontinuous normal finite_index

attribute [simp] p_mark p_act p_scale area_mark area_act area_scale N_smul N_mark N_scale

variable (C : Cone)

/-- Unit-area marked surfaces. -/
abbrev Y := {x : C.X // C.area x = 1}

/-- Radius (sqrt area). -/
def radius (x : C.X) : Radius := ⟨Real.sqrt (C.area x), Real.sqrt_pos.2 (C.area_pos x)⟩

/-- Area normalization. -/
def toUnit (x : C.X) : C.Y :=
  ⟨(C.radius x)⁻¹ • x, by
    rw [C.area_scale]
    change (Real.sqrt (C.area x))⁻¹^2 * _ = 1
    rw [inv_pow, Real.sq_sqrt (C.area_pos x).le, inv_mul_cancel₀ (C.area_pos x).ne']⟩

instance : MulAction C.Γ C.Y where
  smul γ x := ⟨γ • x.val, (C.area_mark γ x.val).trans x.prop⟩
  one_smul x := Subtype.ext (one_smul C.Γ x.val)
  mul_smul γ δ x := Subtype.ext (mul_smul γ δ x.val)

instance : MulAction G C.Y where
  smul g x := ⟨g • x.val, (C.area_act g x.val).trans x.prop⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

instance : SMulCommClass C.Γ G C.Y :=
  ⟨fun γ g x => Subtype.ext (smul_comm γ g x.val)⟩

instance : SMulCommClass G C.Γ C.Y := .symm ..

@[simp, norm_cast] lemma coe_Y_mark (γ : C.Γ) (x : C.Y) :
    (↑(γ • x) : C.X) = γ • (x : C.X) := rfl

@[simp, norm_cast] lemma coe_Y_act (g : G) (x : C.Y) :
    (↑(g • x) : C.X) = g • (x : C.X) := rfl

instance : ContinuousSMul G C.Y where
  continuous_smul := (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

instance : ContinuousConstSMul C.Γ C.Y where
  continuous_const_smul γ := (continuous_subtype_val.const_smul γ).subtype_mk _

end Cone

end OAI.NumberTheory.Transcendence.Arcs.T

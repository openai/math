module

public import Mathlib.Analysis.InnerProductSpace.Subspace
public import OAI.NumberTheory.Langlands.HilbRepDefs
public import OAI.Analysis.Langlands.Char

/-!
# Flow on the compact invariants

Paper 2, pullback and descent. Start with any Hilbert (not necessarily
unitary) representation of the motion group. Pullback by a motion is the inverse
operator; pullback on compact invariants by a motion of time `x` gives the flow at `x`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open Analysis.Langlands

local notation "T" => Multiplicative ℝ

section

variable (V : HilbRep T)

/-- Exponent space `s`. -/
def exponent (s : ℂ) : Submodule ℂ V where
  carrier := {v | ∀ x, V.ρ x v = timeExp s x • v}
  add_mem' h k x := by rw [map_add, smul_add, h x, k x]
  zero_mem' x := by rw [map_zero, smul_zero]
  smul_mem' c _ h x := by rw [map_smul, h x, smul_comm c]

lemma mem_exponent {s} {v : V} : v ∈ V.exponent s ↔ ∀ x, V.ρ x v = timeExp s x • v := .rfl

lemma isClosed_exponent (s : ℂ) : IsClosed (V.exponent s : Set V) := by
  change IsClosed {v | ∀ x, V.ρ x v = timeExp s x • v}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq (V.ρ x).continuous (by fun_prop)

instance (s : ℂ) : CompleteSpace (V.exponent s) :=
  (V.isClosed_exponent s).completeSpace_coe

/-- Weight (half the cohomological degree). -/
def HasWeight (w : ℝ) : Prop :=
  ∀ x v, ‖V.ρ x v‖ = Real.exp (w * x.toAdd) * ‖v‖

end

lemma HasWeight.re_eq {V : HilbRep T} {w : ℝ} (hw : V.HasWeight w)
    {s : ℂ} (hs : V.exponent s ≠ ⊥) : s.re = w := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  have h := hw (.ofAdd 1) v
  rw [V.mem_exponent.mp hv, norm_smul] at h
  simpa [timeExp_apply, Complex.norm_exp] using mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0) h

variable {K : Type*} [Group K] [TopologicalSpace K] (V : HilbRep (TimeGroup K))

/-- Compact invariants. -/
def field : Submodule ℂ V where
  carrier := {v | ∀ k, V.ρ (1, k) v = v}
  add_mem' h k x := by rw [map_add, h x, k x]
  zero_mem' x := map_zero _
  smul_mem' _ _ h x := by rw [map_smul, h x]

lemma mem_field {v : V} : v ∈ V.field ↔ ∀ k, V.ρ (1, k) v = v := .rfl

lemma isClosed_field : IsClosed (V.field : Set V) := by
  change IsClosed {v | ∀ k, V.ρ (1, k) v = v}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (V.ρ _).continuous continuous_id

instance : CompleteSpace V.field := V.isClosed_field.completeSpace_coe

lemma time_mem_field (x : T) {v} (hv : v ∈ V.field) : V.ρ (x, 1) v ∈ V.field := by
  rw [mem_field] at hv ⊢
  intro k
  rw [← mul_apply_eq_comp, ← map_mul,
    show (1, k) * (x, 1) = (x, 1) * (1, k) by simp, map_mul, mul_apply_eq_comp, hv]

/-- The flow. The right inverses give a representation as time is commutative. -/
@[instance_reducible]
def flow : HilbRep T where
  V := V.field
  ρ := {
    toFun := fun x => (V.ρ (x⁻¹, 1)).restrict fun _ => V.time_mem_field _
    map_one' := by
      ext v
      change V.ρ ((1 : T)⁻¹, 1) v = v
      rw [inv_one, Prod.mk_one_one, map_one]
      rfl
    map_mul' := by
      intro x y
      ext v
      change V.ρ ((x * y)⁻¹, 1) v = V.ρ _ (V.ρ _ v)
      rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_inv, mul_one]
  }
  continuous_ρ v := continuous_induced_rng.mpr <|
    (V.continuous_ρ v).comp (continuous_inv.prodMk continuous_const)

lemma flow_apply (x : T) (v : V.field) :
    (V.flow.ρ x v).1 = V.ρ (x⁻¹, 1) v := rfl

lemma flow_eq (z : TimeGroup K) (v : V.field) :
    (V.flow.ρ z.1 v).1 = V.ρ z⁻¹ v := by
  rw [flow_apply, show z⁻¹ = (z.1⁻¹, 1) * (1, z.2⁻¹) by ext <;> simp,
    map_mul, mul_apply_eq_comp, V.mem_field.mp v.2]

/-- Exponent space in ambient coordinates. -/
def subexp (s : ℂ) : Submodule ℂ V :=
  (V.flow.exponent s).map V.field.subtype

lemma mem_subexp {s : ℂ} {v} :
    v ∈ V.subexp s ↔ ∀ z : TimeGroup K, V.ρ z⁻¹ v = timeExp s z.1 • v := by
  constructor
  · rintro ⟨v, hv, rfl⟩ z
    change V.ρ z⁻¹ v.val = _
    rw [← flow_eq, V.flow.mem_exponent.mp hv]
    rfl
  · intro h
    have hv : v ∈ V.field := by
      rw [mem_field]
      intro k
      simpa using h (1, k⁻¹)
    refine ⟨⟨v, hv⟩, V.flow.mem_exponent.mpr fun x => Subtype.ext ?_, rfl⟩
    change V.ρ (x⁻¹, 1) v = timeExp s x • v
    simpa using h (x, 1)

/-- All-motion invariants (section 1.3 of Paper 2). -/
def orbifold : Submodule ℂ V := V.subexp 0

lemma mem_orbifold {v} : v ∈ V.orbifold ↔ ∀ z, V.ρ z v = v := by
  simp only [orbifold, mem_subexp, timeExp_apply, zero_mul, Complex.exp_zero, one_smul]
  constructor
  · intro h z; simpa using h z⁻¹
  · intro h z; exact h _

end OAI.NumberTheory.Langlands.HilbRep

module

public import OAI.NumberTheory.Langlands.RestrictedProduct.Units
public import OAI.NumberTheory.Langlands.RestrictedProduct.Topology
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Units and restricted products commute topologically
-/

@[expose] public section

open Filter Set Topology

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open _root_.RestrictedProduct

variable {ι : Type*} {R : ι → Type*} [∀ i, Monoid (R i)] [∀ i, TopologicalSpace (R i)]
variable {S : ι → Type*} [Π i, SetLike (S i) (R i)] [∀ i, SubmonoidClass (S i) (R i)]
variable {B : Π i, S i}

local notation "U" => Πʳ i, [R i, B i]ˣ

@[fun_prop]
theorem continuous_units_eval (i : ι) : Continuous (fun x : U => x i) :=
  Units.continuous_map (f := evalMonoidHom R i) (continuous_eval i)

/-- Topological version of `unitsEquiv`. -/
def unitsHomeo (h : ∀ i, IsOpen (B i : Set (R i))) :
    U ≃ₜ* Πʳ i, [(R i)ˣ, (Submonoid.ofClass (B i)).units] where
  __ := unitsEquiv R
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr (fun x => ?_)
    refine tendsto (fun i => (continuous_units_eval i).tendsto x) ?_
    exact ((eventually_prod h (Units.continuous_val.tendsto x)).and
      (eventually_prod h (Units.continuous_coe_inv.tendsto x)))
  continuous_invFun := by
    rw [Units.continuous_iff]
    have mc := mapAlong_continuous (fun i => (R i)ˣ) R (𝓕₁ := cofinite)
      (A₁ := fun i => (Submonoid.ofClass (B i)).units) (A₂ := fun i => B i)
      id tendsto_id
    constructor
    · exact mc (fun _ => Units.val)
        (.of_forall fun _ _ h => h.1) (fun _ => Units.continuous_val)
    · exact mc (fun _ x => (x⁻¹).val)
        (.of_forall fun _ _ h => h.2) (fun _ => Units.continuous_coe_inv)

@[simp] theorem unitsHomeo_apply (h : ∀ i, IsOpen (B i : Set (R i))) (x : U) (i : ι) :
    unitsHomeo h x i = x i := rfl

@[simp] theorem unitsHomeo_symm_apply (h : ∀ i, IsOpen (B i : Set (R i)))
    (x : Πʳ i, [(R i)ˣ, (Submonoid.ofClass (B i)).units]) (i : ι) :
    (unitsHomeo h).symm x i = x i := rfl

end OAI.NumberTheory.Langlands.RestrictedProduct

theorem OAI.NumberTheory.Langlands.Submonoid.units_isOpen {M : Type*} [Monoid M] [TopologicalSpace M] {S : Submonoid M}
    (h : IsOpen (S : Set M)) : IsOpen (S.units : Set Mˣ) :=
  (h.preimage Units.continuous_val).inter (h.preimage Units.continuous_coe_inv)

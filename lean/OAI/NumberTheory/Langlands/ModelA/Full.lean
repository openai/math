module

public import OAI.NumberTheory.Langlands.PPDefs
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Full system of subgroups for an additive model

This takes *all additive* subgroups. In particular, even over a rational-linear
base, predicates need not be rational subspaces.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ModelA

universe u
variable {C : Ac.{u}} (M : ModelA.{u,u} C)

def fullRaw : RawPP C where
  pred X := AddSubgroup (M.El X)
  latt := inferInstance
  bound := inferInstance
  map f := AddSubgroup.map (M.act f)
  pre f := AddSubgroup.comap (M.act f)

theorem subgroup_mem_sup {X : C} (p q : AddSubgroup (M.El X)) (x) :
    x ∈ p ⊔ q ↔ ∃ y z, y ∈ p ∧ z ∈ q ∧ y + z = x := by
  simp only [AddSubgroup.mem_sup, exists_and_left]

def fullRawModel : M.fullRaw.Model where
  toModelA := M
  mem := fun (p : AddSubgroup _) x => x ∈ p
  le_iff _ _ := .rfl
  mem_top _ := trivial
  mem_bot _ := AddSubgroup.mem_bot
  mem_inf _ _ _ := AddSubgroup.mem_inf
  mem_sup := subgroup_mem_sup M
  mem_map _ _ _ := AddSubgroup.mem_map
  mem_pre _ _ _ := .rfl
  mem_neg _ _ := AddSubgroup.neg_mem_iff _

def fullPP : PP C where
  toRawPP := M.fullRaw
  sound := ⟨M.fullRawModel⟩

def fullModel : M.fullPP.Model := M.fullRawModel

end OAI.NumberTheory.Langlands.ModelA

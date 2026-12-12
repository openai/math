module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CompactSpec
public import OAI.NumberTheory.Transcendence.Groups.Arith.VLe

/-!
# Slice stabilizers

The Sp(ℤ) stabilizer of a slice acts with image `fullLevel`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Exponential.Siegel Analytic
open scoped Matrix.Norms.Elementwise

variable {g : ℕ}

lemma hol_fullLevel (D : Loc g) {e} (he : e ∈ fullLevel D) (τ : Dom D) : HolAt e τ := by
  obtain ⟨γ,hγ⟩ := he
  have h : HolAt γ.act τ.val := holAt_of_analyticAt (γ.analytic τ.prop.1)
  have heq : Subtype.val ∘ e = γ.act ∘ Subtype.val := funext hγ
  have hf : HolAt (Subtype.val ∘ e) τ := heq.symm ▸ h.comp regAt_subtype_val
  exact hf.subtype_mk _

/-- Stabilizer of the domain as a set. Restriction of `γ` is via the right
action by `γ⁻¹`, so is a left action. -/
def stab (D : Loc g) : Subgroup (Gamma g) where
  carrier := {γ | ∃ e : Equiv.Perm (Dom D), ∀ τ, (e τ).val = γ⁻¹.act τ.val}
  one_mem' := ⟨1, fun _ => by simp⟩
  mul_mem' := by
    rintro α β ⟨e,he⟩ ⟨f,hf⟩
    exact ⟨e*f, fun τ => by rw [mul_inv_rev, Gamma.mul_act _ _ τ.prop.1,
      Equiv.Perm.mul_apply, he, hf]⟩
  inv_mem' := by
    rintro γ ⟨e,he⟩
    refine ⟨e⁻¹, fun τ => ?_⟩
    obtain ⟨τ,rfl⟩ := e.surjective τ
    rw [show e⁻¹ (e τ) = τ from e.left_inv _, he,
      ← Gamma.mul_act _ _ τ.prop.1, mul_inv_cancel, Gamma.one_act]

variable {D : Loc g}

lemma mem_stab {γ : Gamma g} :
    γ ∈ stab D ↔ ∃ e : Equiv.Perm (Dom D), ∀ τ, (e τ).val = γ⁻¹.act τ.val := .rfl

def stabAction (D : Loc g) : stab D →* Equiv.Perm (Dom D) where
  toFun γ := (mem_stab.mp γ.prop).choose
  map_one' := Equiv.ext fun τ => Subtype.ext (by
    rw [(mem_stab.mp (one_mem _)).choose_spec]; simp)
  map_mul' γ δ := Equiv.ext fun τ => Subtype.ext (by
    rw [(mem_stab.mp (γ*δ).prop).choose_spec, Equiv.Perm.mul_apply,
      (mem_stab.mp γ.prop).choose_spec, (mem_stab.mp δ.prop).choose_spec,
      Subgroup.coe_mul, mul_inv_rev, Gamma.mul_act _ _ τ.prop.1])

lemma stabAction_apply (γ : stab D) (τ) :
    (stabAction D γ τ).val = (γ.val)⁻¹.act τ.val :=
  (mem_stab.mp γ.prop).choose_spec _

lemma stabAction_range : (stabAction D).range = fullLevel D := by
  ext e
  refine ⟨?_, ?_⟩
  · rintro ⟨γ,rfl⟩
    exact ⟨_,stabAction_apply γ⟩
  · rintro ⟨γ,hγ⟩
    refine ⟨⟨γ⁻¹,e, fun τ => by rw [inv_inv,hγ]⟩, Equiv.ext fun τ => Subtype.ext ?_⟩
    rw [stabAction_apply, hγ]; simp

lemma mem_stab_of_both {γ : Gamma g} (h : Set.MapsTo γ.act (loc D) (loc D))
    (h' : Set.MapsTo γ⁻¹.act (loc D) (loc D)) : γ ∈ stab D :=
  ⟨{ toFun := h'.restrict _ _ _
     invFun := h.restrict _ _ _
     left_inv := fun τ => Subtype.ext (show γ.act (γ⁻¹.act _) = _ from by
       rw [← Gamma.mul_act _ _ τ.prop.1, inv_mul_cancel, Gamma.one_act])
     right_inv := fun τ => Subtype.ext (show γ⁻¹.act (γ.act _) = _ from by
       rw [← Gamma.mul_act _ _ τ.prop.1, mul_inv_cancel, Gamma.one_act]) }, fun _ => rfl⟩

lemma mem_stab_of_slice {γ : Gamma g} (h : γ.slice D = D) : γ ∈ stab D :=
  mem_stab_of_both (fun _ hz => by simpa [h] using γ.act_mem hz)
    (fun _ hz => γ.inv_act_mem (by rwa [h]))

end OAI.NumberTheory.Transcendence.MixedTate.Jets

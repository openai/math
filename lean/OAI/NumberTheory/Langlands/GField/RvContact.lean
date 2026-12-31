module

public import OAI.NumberTheory.Langlands.GField.RealizedGroup
public import OAI.NumberTheory.Langlands.FinPlace.InertiaNum
public import OAI.NumberTheory.Langlands.Ram.Contact

import OAI.NumberTheory.Langlands.FinPlace.ContactTame
import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.LocalFieldFinite

/-! Contact for a realized local Galois extension. -/

namespace OAI.NumberTheory.Langlands.GField

open Langlands Ram

variable {p : ℕ} [hp : Fact p.Prime]
variable (F : GField) (α : ClosureHom ℚ ℚ_[p])

private lemma aux (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [Algebra ℚ_[p] L] [NormSMulClass ℚ_[p] L] (g : Gal(L/ℚ_[p])) (s : F.G)
    (e : (F.visible α).Comp ≃+* L) (he : Isometry e)
    (he' : ∀ x : F, g (e (algebraMap F _ x)) = e (algebraMap F _ (s x))) :
    (F.visible α).inertiaNum s = contactR g := by
  have ha : IsGreatest (Set.range (fun x : integers L => ‖g x - x‖))
      ((F.visible α).displacement s) := by
    have hn := he.norm_map_of_map_zero (map_zero _)
    let f x := e.symm (g (e x))
    have hf (x) : e (f x) = g (e x) := e.apply_symm_apply _
    have hi : Isometry f := fun x y => by rw [← he, hf, hf, Ram.isometry g, he]
    have hm := (F.visible α).displacement_max s hi.continuous (fun x => by
      apply e.injective
      rw [hf,he'])
    have eq (x) : ‖g (e x) - e x‖ = ‖f x - x‖ := by rw [← hf, ← map_sub, hn]
    constructor
    · obtain ⟨x,hx⟩ := hm.1
      have hx' : ‖e x‖ ≤ 1 := by rw [hn]; exact x.prop
      exact ⟨⟨e x, hx'⟩, (eq _).trans hx⟩
    · rintro _ ⟨⟨y,hy⟩,rfl⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      have hx : ‖x‖ ≤ 1 := by rw [← hn]; exact hy
      apply hm.2
      exact ⟨⟨x,hx⟩, (eq _).symm⟩
  obtain ⟨⟨x,hx⟩,hm⟩ := ha
  change ‖g x - x‖ = _ at hx
  have he : contact g = depth ℚ_[p] (g x - x) := by
    refine le_antisymm (contact_le_depth g x) (le_contact_iff.mpr fun y => ?_)
    rw [depth_le_depth, hx]
    exact hm ⟨y, rfl⟩
  rw [contactR, he, FinPlace.inertiaNum, ← hx, LField.p_visible]
  by_cases h : g x - x = 0
  · simp [h]
  rw [depth_of_ne_zero _ h, norm_uniformizer_padic, Real.log_inv, div_neg, neg_div]
  rfl

public lemma inertiaNum_rvInc (g : Gal(F.rvExt α/ℚ_[p])) :
    (F.visible α).inertiaNum (F.rvInc α g) = contactR (L := F.rvExt α) g := by
  exact aux F α (F.rvExt α) g _ _ (F.rvIso_isometry α)
    (fun x => by rw [rvIso_algebraMap, rvIso_algebraMap, rvEmb_rvInc])

end OAI.NumberTheory.Langlands.GField

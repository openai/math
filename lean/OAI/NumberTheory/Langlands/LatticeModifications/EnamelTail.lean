module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel
public import OAI.NumberTheory.Langlands.LatticeModifications.FacetTail

/-!
# Rates and enamel for physical tail coupons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac
open Depths

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]

lemma h_cost {X : C} (x : Sb X) (t : ℝ) :
    (len C).h x.obj t = rk x - rk ((tau t _).push x) := by
  apply eq_sub_of_add_eq'
  have a := (len C).sb_D_add_h x.obj t
  rw [← (len C).sb_push_monic x.incl_monic, ← tau_range,
    ← Mor.range_seq, tau_nat, Mor.range_seq, Sb.range_incl] at a
  exact a

variable [LocalCore C] [GenericKit.{u}] [LengthComplete C]
  {A B D : FB C} {W h r s : ℝ}

lemma tail_rate (hr : r ≤ W) (S : Sb (gen C A)) :
    rate (genTail W r S) ≤ rk S := by
  rw [rate, Length.profile_zero_le_iff]
  intro t
  have hs : 0 ≤ rk S := (len _).sb_nonneg _
  rw [h_cost]
  rcases le_total 0 t with ht | ht
  · rw [lower_genTail hr ht, rk_genTail_of_le hr,
      rk_genTail_of_le ((sub_le_self _ ht).trans hr), ← sub_mul,
      max_eq_left ht]
    exact mul_le_mul_of_nonneg_right (by grind) hs
  · rw [tau_nonpos ht, Mor.aid_push, sub_self]
    positivity

lemma tail_atRate (hh : 0 ≤ h) (hh' : h ≤ W) (hr : r ≤ h) (S : Sb (gen C A)) :
    AtRate h (rk S) (genTail W r S) :=
  ⟨killed_genTail hh hh' hr S, tail_rate (hr.trans hh') S⟩

variable [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  (e : IsoA (A ⊗ₒ B) D)

lemma enamel_tail (hh : 0 ≤ h) (hw : h ≤ W) (hr : r ≤ h) (hs : s ≤ h)
    (S : Sb (gen C A)) (T : Sb (gen C B)) :
    enamel e h (genTail W r S) (genTail W s T) =
      genTail W (r+s-h) (((gen C).iso e).sub (S.tensor (Y := gen C B) T)) := by
  rw [enamel, facet_genTail hh hw hr hs,
    ← genTail_push e.hom_isIso.strictMono]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications

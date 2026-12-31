module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Wick
public import OAI.NumberTheory.Langlands.LatticeModifications.EnamelTail

/-!
# Clipping generic candles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands


open Depths
open scoped Ac
set_option autoImplicit false

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]

variable [GenericKit.{u}] [LengthComplete C]
  {A : FB C} {W P h : ℝ}

lemma dunk_gen (pw : P ≤ W) (hh : 0 ≤ h) (S : Sb (gen C A)) :
    dunk h (genTail W P S) = genTail W (P-h) S := lower_genTail pw hh _

lemma crop_gen (pw : P ≤ W) (hh : 0 ≤ h) (hp : h ≤ P) (S : Sb (gen C A)) :
    crop h (genTail W P S) = genTail W h S := by
  have le : genTail W h S ≤ crop h (genTail W P S) := by
    refine le_inf ?_ (killed_cut_iff.mp (killed_genTail hh (hp.trans pw) le_rfl S))
    simpa only [dunk_gen pw (sub_nonneg.mpr hp), sub_sub_cancel]
      using dunk_le (P-h) (genTail W P S)
  apply le_antisymm (gap_nonpos.mp _) le
  rw [gap, inf_eq_right.mpr le, crop_rk, dunk_gen pw hh, rk_genTail_of_le pw,
    rk_genTail_of_le ((sub_le_self _ hh).trans pw), rk_genTail_of_le (hp.trans pw),
    max_eq_left (hh.trans hp), max_eq_left (sub_nonneg.mpr hp), max_eq_left hh, sub_mul]
  exact (sub_nonpos.mpr (by rw [sub_sub_cancel]))


lemma linear_gen (hh : 0 ≤ h) (hw : h ≤ W) (S : Sb (gen C A)) (t : ℝ) :
    (len C).h (genTail W h S).obj t = max (min t h) 0 * rk S := by
  rw [h_cost]
  rcases le_total t 0 with ht|ht
  · rw [tau_nonpos ht, Mor.aid_push, sub_self, max_eq_right ((min_le_left ..).trans ht), zero_mul]
  · rw [lower_genTail hw ht, rk_genTail_of_le hw, rk_genTail_of_le ((sub_le_self _ ht).trans hw),
      ← sub_mul]
    congr 1
    grind

open MeasureTheory

variable [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  [Subsingleton (Eval C)]
  {B D : FB C}
  (e : IsoA (A ⊗ₒ B) D)
  {x : Sb (win W A)}

lemma enamel_gen_rk (hh : 0 ≤ h) (hw : h ≤ W) (hx : Killed h x.obj) (S : Sb (gen C B)) :
    rk (enamel e h x (genTail W h S)) = rk x * rk S := by
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure (evalLaw C)
  have E := facet_length (hh.trans hw) z hh hx (killed_genTail hh hw le_rfl S)
  rw [evlen_eq_scalar] at E
  change (len C).sb (((win W).iso e).hom.push _) = (len C) x.obj * _
  rw [(len C).sb_push_monic ((win W).iso e).hom_monic, E, ← (len C).h_killed hx,
    ← (len C).integral_profile_zero x.obj hh]
  let p := (len C).profile x.obj
  have r : ∫ t in (0:ℝ)..h, p (h-t) = ∫ t in (0:ℝ)..h, p t := by
    rw [intervalIntegral.integral_comp_sub_left p, sub_self, sub_zero]
  rw [← r, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp [p]
  rw [(len C).profile_of_linear (linear_gen hh hw S), ite_eq_left
    (max_lt ht.2 (ht.1.trans ht.2))]

omit [GenericKit.{u}] [LengthComplete C] in
lemma enamel_killed (hw : 0 ≤ W) (hx : Killed h x.obj)
    {y : Sb (win W B)} (hy : Killed h y.obj) : Killed h (enamel e h x y).obj :=
  (AtRate.enamel e hw ⟨hx, le_rfl⟩ ⟨hy, le_rfl⟩).killed

omit [Subsingleton (Eval C)] in
lemma enamel_gen_subdivide (hh : 0 ≤ h) (hp : h ≤ P) (hw : P ≤ W)
    (hx : Killed h x.obj) (S : Sb (gen C B)) :
    enamel e P x (genTail W P S) = enamel e h x (genTail W h S) := by
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hp
  unfold enamel facet
  rw [diamond_subdivide hh ht hx (killed_genTail (hh.trans hp) hw le_rfl S),
    lower_genTail hw ht, add_sub_cancel_right]

lemma crop_enamel_gen (hh : 0 ≤ h) (hp : h ≤ P) (hw : P ≤ W)
    (hx : Killed P x.obj) (S : Sb (gen C B)) :
    crop h (enamel e P x (genTail W P S)) =
      enamel e h (crop h x) (genTail W h S) := by
  have pp := hh.trans hp
  have ww := pp.trans hw
  have ky := killed_genTail pp hw le_rfl S
  have le : enamel e h (crop h x) (genTail W h S) ≤ crop h (enamel e P x (genTail W P S)) := by
    apply le_inf
    · rw [← enamel_gen_subdivide e hh hp hw (crop_killed ..)]
      exact enamel_le e hx ky inf_le_left le_rfl
    · exact killed_cut_iff.mp (enamel_killed e ww (crop_killed ..)
        (killed_genTail hh (hp.trans hw) le_rfl S))
  apply le_antisymm (gap_nonpos.mp _) le
  rw [gap, inf_eq_right.mpr le, crop_rk, enamel_gen_rk e pp hw hx, dunk,
    ← enamel_tau_left e ww hx ky, enamel_gen_rk e pp hw (killed_cut_push hx _),
    enamel_gen_rk e hh (hp.trans hw) (crop_killed ..), crop_rk, ← sub_mul, dunk, sub_self]

lemma slide_enamel_gen (hh : 0 ≤ h) (hp : h ≤ P) (hw : P ≤ W)
    (hx : Killed P x.obj) (S : Sb (gen C B)) (t : ℝ) :
    crop h (dunk t (enamel e P x (genTail W P S))) =
      enamel e h (crop h (dunk t x)) (genTail W h S) := by
  rw [dunk, ← enamel_tau_left e ((hh.trans hp).trans hw) hx
      (killed_genTail (hh.trans hp) hw le_rfl S),
      crop_enamel_gen e hh hp hw (killed_cut_push hx _)]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Glass

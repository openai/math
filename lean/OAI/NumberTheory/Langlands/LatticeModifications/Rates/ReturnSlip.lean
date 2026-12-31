module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Invoice
public import OAI.NumberTheory.Langlands.Portrait.ProfileWindow
public import OAI.NumberTheory.Langlands.Portrait.PortraitFace

import OAI.NumberTheory.Langlands.Length.WinProfile

import OAI.NumberTheory.Langlands.CoreBasic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Translating residue gains to invoices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands
open scoped Ac
open Depths

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C]
  {A B : FB C} {P : FG C} {L : LForm P} {x : L.Cell}
  {H : ℝ}

theorem thick_genRed (s : Sb (gen C A)) (H : ℝ) :
    thick (genRed H s) ≤ rk s := by
  obtain ⟨_,_,_,_,h,rfl⟩ := gen_lift_cut s
  rw [genRed_range h.mono, Sb.rk_eq]
  refine (thick_range _).trans ?_
  change _ ≤ (len _).rk _
  rw [Length.rk_monic _ h.mono.gen, len_gen, Length.profile_win]
  split
  · exact le_rfl
  · exact (len C).nonneg _

theorem thick_patch (a : Portrait x A) (s : Sb P) (H : ℝ) :
    thick (a.patch H s) ≤ rk s := by
  refine (thick_genRed _ _).trans ?_
  rw [Sb.rk_eq, (len _).sb_push_monic a.iso.inv_monic, ← Sb.rk_eq]

variable [ResidueKit.{0}] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

/-- Window-length return from residence on any finite family in one portrait. -/
def Returns (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] : Prop :=
  ∀ {A B : FB C} {P : FG C} {L : LForm P} {x : L.Cell} (a : Portrait x A) (g : Mor A B)
    {ι : Type} (I : Finset ι) (s : ι → Sb P) {H t : ℝ}, 0 ≤ t → t ≤ H →
    t * rk (((res C).map g).push (I.sup (fun i => a.face (s i)))) ≤
      rk (spend (H-t) (((win H).map g).push (I.sup fun i => a.patch H (s i))))

namespace Returns

open Combinatorics.Langlands

variable {m v d ε : ℝ}

lemma exhibit (h : Returns C)
    (a : Portrait x A) (g : Mor A B) (s : Sb P)
    (X : Sb (win H B)) (hH : 0 ≤ H) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (cap : thick X ≤ m)
    (deliver : gap (spend v (((win H).map g).push (a.patch H s))) X ≤ ε)
    (reserve : m ≤ rk (((res C).map g).push (a.face s)) + d) :
    Exhibit H X m v (ε + d*H) := by
  refine exhibit_of_pos hv cap (add_nonneg ((gap_nonneg ..).trans deliver)
    (mul_nonneg hd hH)) fun hp => ?_
  have z := h a g {()} (fun _ => s) (sub_nonneg.mpr hp.le) (sub_le_self H hv)
  rw [sub_sub_cancel, Finset.sup_singleton, Finset.sup_singleton] at z
  have g' := through_gap (spend v (((win H).map g).push (a.patch H s))) X (H-v)
  rw [through_spend _ hv, inf_eq_left.mpr (spend_mono _ le_top)] at g'
  linarith only [g',z,deliver,mul_nonneg hd hv,
    mul_le_mul_of_nonneg_left reserve (sub_nonneg.mpr hp.le)]

lemma gain (h : Returns C)
    (a : Portrait x A) (g : Mor A B)
    {ι : Type} (I : Finset ι) (s : ι → Sb P)
    {X : C} (f : Mor X (win H B)) (T : ι → Sb X)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ H) (hd : 0 ≤ d)
    (deliver : ∀ i ∈ I,
      gap (spend (H-t) (((win H).map g).push (a.patch H (s i)))) (f.push (T i)) ≤ ε)
    (reserve : m ≤ rk (((res C).map g).push (I.sup fun i => a.face (s i))) + I.card * d) :
    t*m ≤ gap (I.sup T) f.ker + I.card * (ε + d*H) := by
  rw [← f.pull_bot, ← f.gap_gc, gap_eq, sup_bot_eq, Sb.rk_bot, sub_zero]
  let Y i := ((win H).map g).push (a.patch H (s i))
  have z := h a g I s ht ht'
  conv_rhs at z => rw [push_fin_sup, spend_sup]
  let Z i := spend (H-t) (Y i)
  have e : gap (I.sup Z) (f.push (I.sup T)) ≤ I.card * ε := by
    rw [push_fin_sup, ← nsmul_eq_mul, ← Finset.sum_const]
    exact (gap_sup ..).trans (Finset.sum_le_sum deliver)
  change t * _ ≤ rk (I.sup Z) at z
  rw [gap] at e
  have m0 : (0:ℝ) ≤ I.card * d := by positivity
  have r := rk_mono (inf_le_right (a := I.sup Z) (b := f.push (I.sup T)))
  linarith only [e,z,r,mul_le_mul_of_nonneg_left ht' m0,
    mul_le_mul_of_nonneg_left reserve ht]

end Returns
end OAI.NumberTheory.Langlands.LatticeModifications.Rates

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayDeliver
public import OAI.CategoryTheory.Langlands.ReductionTensor

import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.Right

/-!
# Passive arrays

Infinitesimal lower bounds on ranks of packed arrays in narrow windows
allow passing *arbitrary* pressure secants through the array, with or
without the array depending on the active lot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open CategoryTheory.Langlands
open Rates Depths
open scoped Ac

universe u

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] {A B : FB C} {I J : Type*} [Fintype I] [Fintype J]
  {p q H : ℝ}

def Fills (x : I → Sb (gen C A)) (p : ℝ) : Prop :=
  ∀ H, 0 < H → p * H ≤ rk (Finset.univ.sup fun i => genRed H (x i))

variable {x : I → Sb (gen C A)}


lemma Fills.of_hits {y : J → Sb (gen C A)} (hx : Fills x p)
    (hy : ∀ i, ∃ j, y j = x i) : Fills y p := by
  intro H hH
  refine (hx H hH).trans (rk_mono (Finset.sup_le fun i _ => ?_))
  obtain ⟨j, hj⟩ := hy i
  rw [← hj]
  exact Finset.le_sup (f := fun k => genRed H (y k)) (Finset.mem_univ j)

lemma Fills.of_rank (i : I) (hi : p ≤ rk (x i)) : Fills x p := by
  intro H hH
  refine le_trans ?_ (rk_mono (Finset.le_sup (Finset.mem_univ i)))
  rw [rk_genRed, max_eq_left hH.le, mul_comm p]
  exact mul_le_mul_of_nonneg_left hi hH.le

lemma Fills.iso (hx : Fills x p) (f : IsoA A B) :
    Fills (fun i => ((gen C).iso f).sub (x i)) p := by
  intro H hH
  change _ ≤ rk (Finset.univ.sup fun i => genRed H (((gen C).map f.hom).push (x i)))
  simp_rw [genRed_push f.hom_isIso.strictMono, ← push_fin_sup, Sb.rk_eq]
  rw [(len C).sb_push_monic (show ((win H).map f.hom).Monic from ((win H).iso f).hom_monic)]
  exact hx H hH

open Filter Topology
omit [GenericKit.{u}] [LengthComplete C] in
lemma visible_of_down [LocalCore C] {s : Sb (win H A)} (hH : 0 < H)
    (hs : ∀ d, 0 < d → ∀ h : d ≤ H, p * d ≤ rk ((down A h).push s)) :
    p ≤ len C (win 1 A) - (len C).profile s.quot 0 := by
  rw [le_sub_comm]
  apply le_of_tendsto ((len C).tendsto_sec s.quot le_rfl)
  filter_upwards [Ioc_mem_nhdsGT hH] with d hd
  have e : (len C).rk (Tmap d s.incl) = rk ((down A hd.2).push s) := by
    rw [Sb.rk_eq, ← Length.rk_incl_seq, Length.rk_Tmap, ← (tailProj_down A hd.2).ker,
      ← Mor.ker_seq, sub_eq_iff_eq_add']
    exact ((len C).ker_add_rk _).symm
  have b := (len C).h_exact_T s.short.exact s.proj_epic d
  rw [e, Length.h_win, min_eq_left hd.2, max_eq_left hd.1.le] at b
  rw [Length.sec, Length.h_zero, sub_zero, sub_zero, div_le_iff₀ hd.1]
  linarith only [b, hs d hd.1 hd.2]

lemma Fills.visible [LocalCore C] (hx : Fills x p) (hH : 0 < H) :
    p ≤ len C (win 1 A) -
      (len C).profile (Finset.univ.sup fun i => genRed H (x i)).quot 0 := by
  apply visible_of_down hH
  intro d hd h
  simp only [push_fin_sup, genRed_down]
  exact hx _ hd


omit [GenericKit.{u}] in
lemma finSup_tensor {N : Ac} [Abel N] [SemTensor N] [TensorRightExact N]
    {X Y : N} {ι : Type*} (s : Finset ι) (x : ι → Sb X) (y : Sb Y) :
    (s.sup x).tensor y = s.sup fun i => (x i).tensor y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => rw [Finset.sup_insert, Finset.sup_insert, Sb.sup_tensor, ih]

omit [GenericKit.{u}] in
lemma gap_push {N : Ac} [Abel N] [Measured N] {X Y : N} {f : Mor X Y}
    (hf : f.Monic) (x y : Sb X) : gap (f.push x) (f.push y) = gap x y := by
  simp only [gap_eq, ← Mor.push_sup, Sb.rk_eq, (len N).sb_push_monic hf]

variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

lemma Fills.tensor {y : J → Sb (gen C B)} (hx : Fills x p) (hp : 0 ≤ p)
    (hy : Fills y q) :
    Fills (A := A ⊗ₒ B) (fun ij : I × J => (x ij.1).tensor (y ij.2)) (p * q) := by
  intro H hH
  rw [← Finset.univ_product_univ, Finset.sup_product_left, mul_assoc]
  simp only [genRed_tensor]
  apply (mul_le_mul_of_nonneg_left (hy H hH) hp).trans
  have h :=
    mul_gap_le_gap_tensor (hx.visible hH) (Finset.univ.sup fun j => genRed H (y j)) ⊥ (killed_win ..)
  simp only [Sb.tensor_bot, gap_eq, sup_bot_eq, Sb.rk_bot, sub_zero] at h
  rw [finSup_tensor] at h
  simp_rw [tensor_fin_sup] at h
  exact h


/-- Expanded rectangular array: active secant survives passive filling on
a potentially different passive family for each active lot. -/
lemma gap_through (hH : 0 < H) {x : I → J → Sb (gen C A)} (hx : ∀ i, Fills (x i) p)
    (r r' : I → Sb (win H B)) :
    p * gap (Finset.univ.sup r') (Finset.univ.sup r) ≤
      gap (Finset.univ.sup fun k : I × J => (genRed H (x k.1 k.2)).tensor (r' k.1))
          (Finset.univ.sup fun k : I × J => (genRed H (x k.1 k.2)).tensor (r k.1)) := by
  rw [← Finset.univ_product_univ, Finset.sup_product_left, Finset.sup_product_left]
  simp_rw [← finSup_tensor]
  refine (array_visible _ _ _ _ _ (fun i _ _ => (hx i).visible hH)).trans
    (gap_anti_right (Finset.sup_le fun i hi => ?_) _)
  exact Sb.tensor_mono le_top (Finset.le_sup hi)

/-- Price secant through a map realizing a woven tensor as a generic cut. -/
lemma gap_woven (hH : 0 < H) {x : I → J → Sb (gen C A)} (hx : ∀ i, Fills (x i) p)
    (r : I → Sb (gen C B)) {T : FB C} (y : I × J → Sb (gen C T)) (f : IsoA (A ⊗ₒ B) T)
    (hw : ∀ i j, y (i,j) = ((gen C).iso f).sub ((x i j).tensor (r i))) (a b : ℝ) :
    p * gap (Finset.univ.sup fun i => genTail H b (r i)) (Finset.univ.sup fun i => genTail H a (r i)) ≤
      gap (Finset.univ.sup fun k => genTail H b (y k)) (Finset.univ.sup fun k => genTail H a (y k)) := by
  have eq k : y k = ((gen C).map f.hom).push ((x k.1 k.2).tensor (r k.1)) := hw _ _
  simp only [eq, genTail_push f.hom_isIso.strictMono, genTail_tensor, ← push_fin_sup]
  rw [gap_push (show ((win H).map f.hom).Monic from ((win H).iso f).hom_monic)]
  exact gap_through hH hx (fun i => genTail H a (r i)) (fun i => genTail H b (r i))

end OAI.NumberTheory.Langlands.LatticeModifications.Seed

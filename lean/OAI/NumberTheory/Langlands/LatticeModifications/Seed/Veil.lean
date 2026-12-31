module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Coupon.Redeem
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Fill

import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Veiling a coupon trial by passive arrays
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open CategoryTheory.Langlands
open Rates
open scoped Ac

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]

lemma through_monic {X Y : C} {f : Mor X Y} (hf : f.Monic) (x : Sb X) (d : ℝ) :
    through (f.push x) d = through x d := by
  rw [through, ← push_spend, gap_push hf]
  rfl

variable [LocalCore C]

section

variable [GenericKit.{u}]
  [LengthComplete C] {A : FB C}

lemma thick_red {H : ℝ} (hH : 0 < H) (x : Sb (gen C A)) :
    thick (genRed H x) = rk x := by
  obtain ⟨B,_,f,_,h,rfl⟩ := gen_lift_cut x
  rw [genRed_range h.mono, ← Mor.push_top, thick_push_monic (h.mono H),
    thick_top, Length.profile_win, max_self, ite_eq_left hH]
  change _ = (len (FG C)).rk _
  rw [Length.rk_monic _ h.mono.gen, len_gen]

lemma pays_red [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {ι : Type*} [Fintype ι] {p : ℝ}
    (x : ι → Sb (gen C A)) (hx : ∀ i, p ≤ rk (x i)) (H : ℝ) :
    Pays H (fun i => genRed H (x i)) p 0 0 0 := by
  refine pays_zero_of_thickness fun i hH => visible_of_down hH ?_
  intro d hd h
  rw [genRed_down, rk_genRed, max_eq_left hd.le, mul_comm p]
  exact mul_le_mul_of_nonneg_left (hx i) hd.le

end

namespace Coupon

variable {G I J : Type*} [Fintype I] [Fintype J]
  {q : Coupon G} {p p' K K' H err : ℝ}

lemma Trial.map {X Y : C} {x : G × I → Sb X} (hx : q.Trial x p K err)
    {f : Mor X Y} (hf : f.Monic) :
    q.Trial (fun i => f.push (x i)) p K err := by
  refine ⟨hx.mass, fun i => (thick_push_le ..).trans (hx.cap _), hx.noise, fun g => ?_⟩
  obtain ⟨D,mute,gain⟩ := hx.gain g
  refine ⟨f.push D, fun i => ?_, ?_⟩
  · rw [← push_spend, gap_push hf]
    exact mute i
  · simp only [← push_spend, ← push_fin_sup, gap_push hf]
    exact gain

variable [GenericKit.{u}] [LengthComplete C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] {A B : FB C}

lemma Trial.veil {x : G × I → Sb (win H A)}
    (hx : q.Trial x p K err) (hH : 0 < H)
    (y : G × I → J → Sb (gen C B)) (hp : 0 ≤ p') (hK : 0 ≤ K')
    (cap : ∀ i j, rk (y i j) ≤ p')
    (fills : ∀ i, Fills (y i) (p' * K')) :
    q.Trial (fun k : G × I × J =>
      (genRed H (y (k.1,k.2.1) k.2.2)).tensor (x (k.1,k.2.1))) (p' * p) (K' * K) err := by
  have ht i j : thick (genRed H (y i j)) ≤ p' := by
    rw [thick_red hH]; exact cap ..
  refine ⟨mul_nonneg hp hx.mass, (fun _ => (thick_tensor ..).trans
    (mul_le_mul (ht ..) (hx.cap _) (thick_nonneg _) hp)), hx.noise, fun g => ?_⟩
  obtain ⟨D,mute,gain⟩ := hx.gain g
  refine ⟨(⊤ : Sb (win H B)).tensor D, ?_, ?_⟩
  · rintro ⟨h,i,j⟩
    rw [← tensor_spend_right]
    let t := genRed H (y (h,i) j)
    let r := spend (q.mute g h) (x (h,i))
    refine (gap_anti_right (Sb.tensor_mono (show t ≤ ⊤ from le_top) le_rfl) _).trans ?_
    change gap (t.tensor r) (t.tensor D) ≤ _
    rw [← Sb.braid_push_tensor r t, ← Sb.braid_push_tensor D t]
    apply (Mor.gap_push ..).trans
    apply (gap_tensor _ _ _ (killed_win ..)).trans
    rw [mul_comm (gap ..), mul_assoc p' p]
    exact mul_le_mul (ht ..) (mute (h,i)) (gap_nonneg ..) hp
  · rw [← Finset.univ_product_univ, Finset.sup_product_left]
    simp only [← tensor_spend_right, ← finSup_tensor]
    refine le_trans ?_ (array_visible A D _ _ _
      (fun i _ _ => (fills (g,i)).visible hH))
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left gain (mul_nonneg hp hK))

end Coupon
end OAI.NumberTheory.Langlands.LatticeModifications.Seed

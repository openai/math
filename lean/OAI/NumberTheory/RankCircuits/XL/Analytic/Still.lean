module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Stout

/-!
# Cusp labels at level three and four
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open ModularGroup

def Still (b : ℕ) (γ : SG) : Prop := (sg (ZMod b) γ).c = 0

variable {b : ℕ} {γ δ : SG}

namespace Still

lemma one : Still b 1 := by rw [Still,map_one,GL2.one_c]

lemma mul (h : Still b γ) (h' : Still b δ) : Still b (γ*δ) := by
  rw [Still,map_mul,GL2.mul_c,h,h',zero_mul,mul_zero,add_zero]

lemma inv (h : Still b γ) : Still b γ⁻¹ := by
  rw [Still,map_inv,GL2.inv_c,h,neg_zero,mul_zero]

lemma inv_iff : Still b γ⁻¹ ↔ Still b γ :=
  ⟨fun h => inv_inv γ ▸ h.inv, inv⟩

lemma right (h : Still b γ) : Still b (δ*γ) ↔ Still b δ :=
  ⟨fun e => mul_inv_cancel_right δ γ ▸ e.mul h.inv, fun e => e.mul h⟩

lemma t : Still b T := by
  rw [Still,sg_c]
  exact Int.cast_zero

lemma not_s (hb : Pedestal b) : ¬ Still b S := by
  rw [Still,sg_c, show S.val 1 0 = 1 by rfl, Int.cast_one]
  exact one_mod hb.large

lemma by_s : Still b (γ*S⁻¹) ↔ (sg (ZMod b) γ).d = 0 := by
  have e : sg (ZMod b) S = GL2.turn := by
    ext
    · exact Int.cast_zero
    · change ((-1:ℤ) : ZMod b) = -1; simp
    · exact Int.cast_one
    · exact Int.cast_zero
  rw [Still,map_mul,map_inv,e,GL2.mul_c,GL2.inv_a,GL2.inv_c]
  simp

lemma units (hb : Pedestal b) :
    ∀ x y : ZMod b, x*y=1 → x=y ∧ (y=1 ∨ y= -1) := by
  rcases hb with rfl | rfl <;> decide

lemma diag (h : Still b γ) (hb : Pedestal b) :
    let g := sg (ZMod b) γ
    g.a = g.d ∧ (g.d = 1 ∨ g.d = -1) := by
  apply units hb
  have e := congrArg Units.val (det_sg (ZMod b) γ)
  rwa [GL2.val_det,h,mul_zero,sub_zero] at e

open scoped Matrix

lemma upper (h : Still b γ) (hb : Pedestal b) :
    ∃ δ r, sg (ZMod b) δ = sg (ZMod b) γ ∧ Line (sgQ δ) 1 r := by
  let g := sg (ZMod b) γ
  obtain ⟨ha,hd⟩ := h.diag hb
  obtain ⟨D,u,v⟩ : ∃ D : ℤ, D*D=1 ∧ (D : ZMod b) = g.d := by
    rcases hd with e|e
    · exact ⟨1, by decide, (Int.cast_one ..).trans e.symm⟩
    · exact ⟨-1, by decide, by simp [g,e]⟩
  obtain ⟨B,w⟩ := ZMod.intCast_surjective g.b
  let δ : SG := ⟨!![D,B; 0,D], by simpa [Matrix.det_fin_two]⟩
  refine ⟨δ, (B:ℚ)/D, ?_, ?_⟩
  · ext
    · exact v.trans ha.symm
    · exact w
    · rw [h]; exact Int.cast_zero
    · exact v
  · have dn : D ≠ 0 := fun e => zero_ne_one ((zero_mul D).symm.trans
      (show 0 * D = 1 by rw [← e,u]))
    have l := line_of_upper (sgQ δ) Int.cast_zero
    change Line (sgQ δ) ((D : ℚ) / D) ((B : ℚ) / D) at l
    rwa [div_self (show (D : ℚ) ≠ 0 by exact_mod_cast dn)] at l

lemma preserves (h : Still b γ) (hb : Pedestal b) {x} (hx : x ∈ full b) :
    far (sgAct γ x) = far x := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  obtain ⟨δ,r,e,l⟩ := h.inv.upper hb
  have hγ : sg (ZMod b) γ = sg (ZMod b) δ⁻¹ := by rw [map_inv,e,map_inv,inv_inv]
  have l' : Line (sgQ δ⁻¹)⁻¹ 1 r := by rw [map_inv,inv_inv]; exact l
  have z (j) : (qxp (sgAct δ⁻¹ x)).coeff j = 0 ↔ (qxp x).coeff j = 0 := by
    have f := l'.coeff x j
    rw [one_mul] at f
    rw [sgAct,f,mul_eq_zero,or_iff_right (Complex.exp_ne_zero _)]
  rw [sgAct_congr hx hγ, far_def, far_def]
  congr 1
  exact eq_of_forall_le_iff (fun c => by simp_rw [HahnSeries.le_orderTop_iff_forall,z])

end Still

noncomputable def flag (b : ℕ) (γ : SG) : ℕ := if (sg (ZMod b) γ).c = 0 then 1 else 0

lemma Still.flag (h : Still b γ) : FieldChart.flag b γ = 1 := ite_eq_left h

lemma flag_zero (h : ¬ Still b γ) : flag b γ = 0 := ite_eq_right h

lemma flag_right (h : Still b γ) : flag b (δ*γ) = flag b δ := by
  by_cases e : Still b δ
  · rw [e.flag,(e.mul h).flag]
  · rw [flag_zero e,flag_zero (h.right.not.mpr e)]

def charge (b : ℕ) (γ : SG) : ℝ := notch b ^ flag b γ

lemma charge_pos (b : ℕ) (γ : SG) : 0 < charge b γ :=
  pow_pos (Real.exp_pos _) _

lemma Still.charge_eq (h : Still b γ) : charge b γ = notch b := by
  rw [charge,h.flag,pow_one]

lemma charge_one (h : ¬ Still b γ) : charge b γ = 1 := by
  rw [charge,flag_zero h,pow_zero]

lemma charge_ge [NeZero b] (γ : SG) : 1 ≤ charge b γ :=
  one_le_pow₀ (notch_gt b).le

private lemma span_pattern (hb : Pedestal b) :
    ∀ c d : ZMod b,
      (c = 0 → d = 1 ∨ d = -1) →
      (d = 0 → c = 1 ∨ c = -1) →
      min (spanZ (c+d)) (spanZ c) + (if c = 0 then 1 else 0) =
        min (spanZ (c+d)) (spanZ d) + (if d = 0 then 1 else 0) := by
  rcases hb with rfl|rfl <;> decide

lemma span_profile (hb : Pedestal b) (γ) :
    let g := sg (ZMod b) γ
    let P := spin g (both b)
    span2 P (spin g (east b)) + flag b γ =
      span2 P (spin g (north b)) + flag b (γ*S⁻¹) := by
  intro g P
  have e : flag b (γ*S⁻¹) = if g.d = 0 then 1 else 0 := by
    split
    next h => exact (Still.by_s.mpr h).flag
    next h => exact flag_zero (Still.by_s.not.mpr h)
  have u (h : g.d = 0) : g.c = 1 ∨ g.c = -1 := by
    have v : -g.b * g.c = 1 := by
      have det : (g.det : ZMod b) = 1 := by rw [show g.det = 1 from det_sg ..]; rfl
      rw [GL2.val_det,h,mul_zero,zero_sub] at det
      rw [neg_mul,det]
    exact (Still.units hb _ _ v).2
  rw [e,flag]
  simpa only [P,span2,spin_snd,both,east,north,mul_one,mul_zero,add_zero,zero_add] using
    span_pattern hb g.c g.d (fun h => (Still.diag h hb).2) u

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic

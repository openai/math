module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.Semaphore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.SumPlane

/-! Divisor sections on the plane as address coefficients. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code Matrix
open scoped Ac Space
set_option autoImplicit false

namespace Signal

variable [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionLaws] [PhaseLaws]



def light (i) (r : Addr) := σ i (tip (origin r)) / hi.c (origin r)
def shadow (i : Bool) : Addr → K0 := if i then light false else -light true

omit [UnaryLaws] in
lemma light_fire (r) : ∃ i, light i r ≠ 0 :=
  let ⟨_,h⟩ := fire (tip (origin r))
  ⟨_,div_ne_zero h (hi.ne _)⟩

omit [TorsionLaws] in
lemma light_red (i p) : light i (redV p) = σ i (tip p) / hi.c p := by
  obtain ⟨l,hl,h⟩ := redV_eq (red_origin (redV p)).symm
  rw [light,h,hi.cocycle _ hl,show tip (p+l) = tip p + tip l by simp [tip]; abel,
    (mem_code.mp (σ_mem i)).1 _ (tip l) ((hl _).add (hl _)), deck_tip]
  exact mul_div_mul_left _ _ (deck_ne _ _ _ _)

abbrev Word (d : ℤ) := Addr → code d 0

variable {z : Probe} (h : z.1+z.2 = 1) {d : ℤ}
include h

omit [TorsionLaws] in
lemma light_path (i r s) :
    light i (r + hi.adr z s) = σ i (s+tip (origin r)) / hi.c (hi.path z (origin r) s) := by
  have he := light_red i (hi.path z (origin r) s)
  rw [hi.red_path,red_origin,tip_path h] at he
  exact he

lemma hi_word (hd : 2 < d) (w : (hi.track z d 0).Seed) :
    ∃ f : Bool → Word d, ∀ r s,
      ∑ i, (f i r).val s * light i (r + hi.adr z s) = (w r).val s := by


  have hm r := hi.mem_scroll.mp (w r).property
  simp only [hi_q,h,one_pow,mul_one,hi_tw h,zero_add] at hm
  choose f hf using fun r => fill hd (hm r)
  refine ⟨Function.swap f, fun r s => ?_⟩
  simp only [Function.swap,light_path h,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul,hf]
  exact mul_inv_cancel_right₀ (hi.ne _) _

omit [TorsionLaws] in
lemma lo_word (w : (lo.track z d 0).Seed) (i) :
    ∃ f : Word d, ∀ r s,
      (f r).val s = (w r).val s * shadow i (r + hi.adr z s) := by
  have hm r := lo.mem_scroll.mp (w r).property
  simp only [lo_q,h,one_pow,mul_one,lo_tw h,zero_add] at hm
  have hl (j r) : (fun s => (w r).val s * light j (r + hi.adr z s)) ∈ code d 0 := by
    have := code_add_mul (hm r) (curve_mem (tip (origin r)) j)
    simp only [neg_add_cancel,add_assoc,add_zero] at this
    convert this using 1
    funext s
    rw [light_path h,div_eq_mul_inv,mul_comm (σ ..),← mul_assoc]
    rfl
  have hs r : (fun s => (w r).val s * shadow i (r + hi.adr z s)) ∈ code d 0 := by
    cases i
    · simp only [shadow,Bool.false_eq_true,↓reduceIte,Pi.neg_apply,mul_neg]
      exact neg_mem (hl true r)
    · exact hl false _
  exact ⟨fun r => ⟨_,hs r⟩,fun _ _ => rfl⟩
end Signal

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

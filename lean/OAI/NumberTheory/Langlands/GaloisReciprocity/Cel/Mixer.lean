module

import Mathlib.MeasureTheory.Integral.Average

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sunny

/-!
# The averaged mixed inequality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


def reach (k : Hands L) (p : TimeGroup L.G) : TimeGroup L.G := (p.1, slide k p.2)

lemma reach_action (k : Hands L) (p : TimeGroup L.G) :
    reach k p = (1, k.2.val) * (p * (1,(k.1.val)⁻¹)) := by
  simp [reach,slide,Prod.ext_iff,mul_assoc]

def roll (k : Hands L) : Score L →ₗ[ℂ] Score L where
  toFun F := Reading.mk (fun p => F (reach k p))
    (remask F.signal ((continuous_slide continuous_const continuous_snd).measurable))
    (fun _ _ h => F.same ⟨h.1, slide_raw k h.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {F G : Score L}

lemma Sunny.roll (hf : Sunny F) (k) : Sunny (roll k F) := fun _ => hf _

lemma Score.Low.roll {B} (hf : Low F B) (k) : Low (roll k F) B :=
  fun p => hf (reach k p)

lemma roll_apply (k) (F : Score L) (p) : roll k F p = F (reach k p) := rfl

lemma mean_roll (F : Score L) (k) : mean (roll k F) = mean F := by
  change (∫ p, roll k F p ∂kappa L.G) = _
  simp only [roll_apply, reach_action]
  rw [integral_mul_right_eq_self (fun p => F (_ * p)), integral_mul_left_eq_self]
  rfl

lemma Oxide.price_roll (s : Oxide L) (hf : Sunny F) (k) : s.price (roll k F) = s.price F := by
  change s.E (fun p => pale F (reach k p)) = _
  simp_rw [reach_action]
  exact (s.laws.mul_right ((pale_signal F).comp_homeomorph (Homeomorph.mulLeft _))
    (fun x => hf.pos (_ * x)) _).trans (s.laws.mul_left (pale_signal _) hf.pos _)

private structure Av (f : Hands L → ℂ) (a : ℂ) : Prop where
  int : Integrable f (palms L)
  eqn : (∫ k, f k ∂palms L) = a

namespace Av

private lemma const (c : ℂ) : Av (L := L) (fun _ => c) c := ⟨integrable_const _,by simp⟩

variable {f g : Hands L → ℂ} {a b : ℂ}

private lemma add (hf : Av f a) (hg : Av g b) : Av (fun k => f k + g k) (a+b) :=
  ⟨hf.int.add hg.int, by rw [integral_add hf.int hg.int,hf.eqn,hg.eqn]⟩

private lemma sub (hf : Av f a) (hg : Av g b) : Av (fun k => f k - g k) (a-b) :=
  ⟨hf.int.sub hg.int, by rw [integral_sub hf.int hg.int,hf.eqn,hg.eqn]⟩

private lemma star (hf : Av f a) : Av (fun k => conj (f k)) (conj a) :=
  ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.int, by rw [integral_conj,hf.eqn]⟩

private lemma mul (hf : Av f a) (c) : Av (fun k => c * f k) (c*a) :=
  ⟨hf.int.const_mul _, by rw [integral_const_mul,hf.eqn]⟩

private lemma sum {α : Type*} (t : Finset α) {f : α → Hands L → ℂ} {a : α → ℂ}
    (h : ∀ i, Av (f i) (a i)) : Av (fun k => ∑ i ∈ t, f i k) (∑ i ∈ t, a i) := by
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; apply const
  | insert i t hi ih => simp_rw [Finset.sum_insert hi]; exact add (h i) ih

end Av

private lemma bump_av (μ : Pair L) [IsFiniteMeasure μ] (t) (F G : Score L) :
    Av (fun k => bump μ t (roll k F) (roll k G)) (bump (drift μ) t F G) := by
  let f (x : ℝ) (p : L.G × L.G) := conj (F (ofAdd x,p.1)) * G (ofAdd (x+t),p.2)
  let g (x : ℝ) k := ∫ p, f x (both k p) ∂μ
  have hi : Integrable (uncurry g) (volume.prod (palms L)) :=
    ((remask (bump_signal t F G) (continuous_both continuous_snd.fst continuous_snd.snd).measurable
      ).comp_homeomorph (Homeomorph.prodAssoc ..)).integrable.integral_prod_left
  refine ⟨hi.integral_prod_right, (integral_integral_swap hi).symm.trans ?_⟩
  unfold bump
  congr 1; funext x
  have hf : IsSignal (f x) :=
    Frame.both_signal (slice _ F) (slice _ G)
  exact ((drift_integral μ hf).trans (integral_integral_swap
    (pull hf (continuous_both continuous_snd continuous_fst).measurable).integrable)).symm

namespace Oxide

variable (s : Oxide L)

private def watt (q : Quarters) : ℝ := s.Sᶜ.indicator (fun _ => primeWeight q) q.1

private lemma polar (hf : Sunny F) (c : ℝ) :
    mean (twist c F) = ↑(∫ z, pale F z * Real.exp (c*z.1.toAdd) ∂kappa L.G) := by
  change (∫ z, twist c F z ∂kappa L.G) = _
  simp [← integral_complex_ofReal,hf.lift,twist_apply,mul_comm]

private lemma fore_eq (hf : Sunny F) (hg : Sunny G) :
    ↑(fore s.S s.Λ (pale F) (pale G)) = lapPair (1/2) F G -
      ∑' q, s.watt q * bump (s.Λ q) (primeTime q) F G := by
  unfold lapPair fore
  rw [← Complex.ofReal_neg,polar hf,polar hg,Complex.conj_ofReal,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_tsum]
  simp_rw [neg_mul, one_div_mul_eq_div, neg_div]
  congr 1
  apply tsum_congr; intro
  simp only [Complex.ofReal_mul, ← integral_complex_ofReal,hf.lift,hg.lift,bump,hf.conj_val,watt]

private def old (F G : Score L) (k : Hands L) :=
  fore s.S s.Λ (pale (roll k F)) (pale (roll k G))

private lemma lap_roll (k : Hands L) (z) :
    lapPair z (roll k F) (roll k G) = lapPair z F G := by
  have e (w) (H : Score L) : twist w (roll k H) = roll k (twist w H) := Reading.ext _ _ fun _ => rfl
  simp only [lapPair,e,mean_roll]

private lemma fore_av (hf : Sunny F) (hg : Sunny G) {a b}
    (ha : Low F (Icc (-a) a)) (hb : Low G (Icc (-b) b)) (t : Finset Quarters)
    (ht : ∀ q ∉ t, a+b < |primeTime q|) :
    Av (fun k => ↑(s.old F G k))
      (lapPair (1/2) F G - ∑ q ∈ t, s.watt q * bump (drift (s.Λ q)) (primeTime q) F G) := by
  have he k : ↑(s.old F G k) = lapPair (1/2) F G -
      ∑ q ∈ t, s.watt q * bump (s.Λ q) (primeTime q) (roll k F) (roll k G) := by
    rw [old,s.fore_eq (hf.roll k) (hg.roll k),lap_roll,tsum_eq_sum]
    intro q hq
    rw [bump_out (ha.roll k) (hb.roll k) (ht q hq),mul_zero]
  simp_rw [he]
  apply Av.sub (Av.const _)
  exact Av.sum t fun q => by
    have := (s.joint q).prob
    exact (bump_av ..).mul _

private lemma choice (hf : Sunny F) (hg : Sunny G) :
    ∃ k, s.old F G k + s.old G F k ≤ (s.cross F G).re := by
  obtain ⟨a,ha⟩ := low F
  obtain ⟨b,hb⟩ := low G
  let t := (finite_primeTime_le (a+b)).toFinset
  have ht : ∀ q ∉ t, a+b < |primeTime q| := by
    intro q h
    simp only [t,Finite.mem_toFinset,mem_ofPred,not_le] at h
    exact h.trans_le (le_abs_self _)
  have ht' : ∀ q ∉ t, b+a < |primeTime q| := by rw [add_comm]; exact ht
  have hv := (s.fore_av hf hg ha hb t ht).add (s.fore_av hg hf hb ha t ht').star
  rw [map_sub, map_sum, sub_add_sub_comm, ← Finset.sum_add_distrib] at hv
  obtain ⟨k,hk⟩ := exists_le_integral hv.int.re
  rw [integral_re hv.int,hv.eqn] at hk
  simp only [Complex.conj_ofReal] at hk
  refine ⟨k,hk.trans_eq ?_⟩
  rw [cross,tsum_eq_sum (s := t)]
  · rw [show ∀ z : ℂ, RCLike.re z = z.re from fun _ => rfl]
    congr 2
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : q.1 ∈ s.S <;> simp [needle,h,watt, Set.indicator, mul_add]
  · intro q h
    simp [needle, bump_out ha hb (ht q h), bump_out hb ha (ht' q h)]

end Oxide

def Apart (F G : Score L) : Prop := ∀ x, F x * G x = 0

lemma Oxide.mix (s : Oxide L) {W} (hw : Sunny W) (hf : Sunny F) (hg : Sunny G)
    (h : Apart F G) :
    (s.price (W+F+G) : EReal) + s.price W ≤
      s.price (W+F) + (s.price (W+G) : EReal) + ↑(s.cross F G).re := by
  obtain ⟨k,hk⟩ := s.choice hf hg
  refine le_trans ?_ (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hk))
  rw [←s.price_roll ((hw.add hf).add hg) k, ←s.price_roll hw k,
      ←s.price_roll (hw.add hf) k, ←s.price_roll (hw.add hg) k]
  simp only [price,map_add]
  apply s.mixed.inequality (pale_signal _) (pale_reads _) (hw.roll k).pos
    (pale_signal _) (pale_reads _) (hf.roll k).pos
    (pale_signal _) (pale_reads _) (hg.roll k).pos
  intro x
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, (hf.roll k).lift,(hg.roll k).lift,
    roll_apply,roll_apply,h,Complex.ofReal_zero]

namespace Oxide

variable (s : Oxide L)

def fee (F : Score L) := (s.price F).toReal

lemma fee_pos (F) : 0 ≤ s.fee F := ENNReal.toReal_nonneg

lemma coe_fee (hf : s.price F ≠ ∞) : (s.fee F : EReal) = s.price F :=
  EReal.coe_ennreal_toReal hf

lemma coe_fee_le (F) : (s.fee F : EReal) ≤ s.price F := by
  by_cases h : s.price F = ∞
  · simp [h]
  · exact (s.coe_fee h).le

lemma fee_mix {W} (hw : Sunny W) (hf : Sunny F) (hg : Sunny G) (h : Apart F G)
    (h₁ : s.price (W+F) ≠ ∞) (h₂ : s.price (W+G) ≠ ∞) :
    s.fee (W+F+G) + s.fee W ≤ s.fee (W+F) + s.fee (W+G) + (s.cross F G).re := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, EReal.coe_add,
    s.coe_fee h₁,s.coe_fee h₂]
  exact (add_le_add (s.coe_fee_le _) (s.coe_fee_le _)).trans (s.mix hw hf hg h)

@[simp] lemma fee_zero : s.fee 0 = 0 := by simp [fee]

lemma fee_add (hf : Sunny F) (hg : Sunny G) (h : Apart F G)
    (h₁ : s.price F ≠ ∞) (h₂ : s.price G ≠ ∞) :
    s.fee (F+G) ≤ s.fee F + s.fee G + (s.cross F G).re := by
  simpa using s.fee_mix .zero hf hg h (by simpa) (by simpa)

lemma fee_mul (hf : Sunny F) (hg : Sunny G) (h₁ : s.price F ≠ ∞) (h₂ : s.price G ≠ ∞) :
    s.fee (F*G) ≤ s.fee F * s.fee G := by
  unfold fee
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top h₁ h₂) (s.price_mul hf h₁ hg h₂)

lemma fee_smul (hf : Sunny F) {c : ℝ} (hc : 0 ≤ c) :
    s.fee (c • F) = c^2 * s.fee F := by simp [fee,s.price_smul hf hc,hc]

lemma fee_shift (hf : Sunny F) (t) : s.fee (shift t F) = s.fee F :=
  congrArg ENNReal.toReal (s.price_shift hf t)

end Oxide

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

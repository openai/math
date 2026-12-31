module
import Mathlib.Topology.Baire.LocallyCompactRegular

import Mathlib.Topology.Algebra.Group.OpenMapping

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sunny
import OAI.Analysis.Langlands.Translate

/-!
# Probability scores and approximation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


variable {F G : Score L}

lemma ink_add (F G : Score L) : ink (F+G) ≤ ink F + ink G := by
  rw [ink,ink,ink, ←integral_add F.signal.integrable.norm G.signal.integrable.norm]
  exact integral_mono (F+G).signal.integrable.norm
    (F.signal.integrable.norm.add G.signal.integrable.norm)
    fun _ => norm_add_le ..

lemma ink_mul (F G : Score L) : ink (F*G) ≤ ink F * ink G :=
  integral_norm_mulConv_le F.signal G.signal

structure Dew (F : Score L) : Prop where
  sunny : Sunny F
  ink_one : ink F = 1

lemma Dew.mean_one (hf : Dew F) : (∫ x, F x ∂kappa L.G) = 1 := by
  change mean F = _
  rw [hf.sunny.mean_eq,hf.ink_one,Complex.ofReal_one]

lemma Dew.mul (hf : Dew F) (hg : Dew G) : Dew (F*G) :=
  ⟨hf.sunny.mul hg.sunny, by rw [hf.sunny.ink_mul hg.sunny,hf.ink_one,hg.ink_one,one_mul]⟩

def sway (F : Score L) (y : TimeGroup L.G) : ℝ :=
  ∫ x, ‖F (x*y⁻¹) - F x‖ ∂kappa L.G

lemma sway_nonneg (F : Score L) (y) : 0 ≤ sway F y :=
  integral_nonneg fun _ => norm_nonneg _

lemma sway_bound (F : Score L) (y) : sway F y ≤ 2*ink F := by
  let μ := kappa L.G
  have h : Integrable F μ := F.signal.integrable
  have hi : Integrable (fun x => F (x*y⁻¹)) μ :=
    (F.signal.comp_homeomorph (Homeomorph.mulRight _)).integrable
  refine (integral_mono (hi.sub h).norm (hi.norm.add h.norm) (fun _ => norm_sub_le ..)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi.norm h.norm, integral_mul_right_eq_self (fun x => ‖F x‖), two_mul]
  exact le_rfl

lemma sway_near (F : Score L) : Tendsto (sway F) (𝓝 1) (𝓝 0) := by
  have h := tendsto_integral_norm_sub_mul_right (μ := kappa L.G) F.signal.integrable 1
  simp only [mul_one] at h
  exact h.comp (by simpa using (continuous_inv.tendsto (1 : TimeGroup L.G)))

lemma sway_ink (hg : Dew G) (F : Score L) :
    ink (F*G-F) ≤ ∫ y, sway F y * ‖G y‖ ∂kappa L.G := by
  let μ := kappa L.G
  have hi : Integrable (fun p => F (p.1 * p.2⁻¹) * G p.2) (μ.prod μ) := by
    rw [integrable_prod_iff' (by fun_prop)]
    constructor
    · refine Eventually.of_forall fun y => ?_
      change Integrable (fun x => F (x*y⁻¹) * G y) μ
      have hi : Integrable (fun x => F (x*y⁻¹)) μ :=
        (F.signal.comp_homeomorph (Homeomorph.mulRight y⁻¹)).integrable
      exact hi.mul_const _
    simp_rw [norm_mul,integral_mul_const, integral_mul_right_eq_self (fun x => ‖F x‖)]
    exact G.signal.integrable.norm.const_mul _
  let g (x y) := F (x*y⁻¹) * G y - F x * G y
  have hj : Integrable (uncurry (fun x y => ‖g x y‖)) (μ.prod μ) :=
    (hi.sub (F.signal.integrable.mul_prod G.signal.integrable)).norm
  have e : (∫ x, ∫ y, ‖g x y‖ ∂μ ∂μ) = ∫ y, sway F y * ‖G y‖ ∂μ := by
    rw [integral_integral_swap hj]
    simp [g,← sub_mul,integral_mul_const,sway,μ]
  refine le_trans ?_ e.le
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    hj.integral_prod_left ?_
  filter_upwards [hi.prod_right_ae] with x hx
  have e' : (∫ y, g x y ∂μ) = (F*G-F) x := by
    rw [Reading.coe_sub, Pi.sub_apply,Score.coe_mul,mulConv_eq_swap]
    unfold g
    rw [integral_sub hx (G.signal.integrable.const_mul _), integral_const_mul,hg.mean_one,mul_one]
  exact e' ▸ norm_integral_le_integral_norm (g x)

lemma Lab.open_q (L : Lab) : IsOpenMap L.q :=
  L.q.toMonoidHom.isOpenMap_of_sigmaCompact L.onto L.q.continuous

lemma sway_own (F : Score L) {a b : L.A} (h : L.q a = L.q b) (t) :
    sway F (t,a) = sway F (t,b) := by
  unfold sway
  congr 1; funext p
  congr 2
  apply F.same
  refine ⟨rfl,?_⟩
  change L.raw (p.2 * a⁻¹.val) = L.raw (p.2 * b⁻¹.val)
  generalize p.2 = x
  induction x using Lab.byAdmission with
  | yes c =>
    change L.raw (c*a⁻¹ : L.A) = L.raw (c*b⁻¹ : L.A)
    simp only [Lab.raw_coe,map_mul,map_inv,h]
  | no x hx =>
    have k (c : L.A) : x * c.val ∉ L.A := by
      intro e
      exact hx (by simpa using L.A.mul_mem e (L.A.inv_mem c.property))
    rw [Lab.raw_of_notMem (k _),Lab.raw_of_notMem (k _)]

def harbor (U : Set Beat) (V : Set L.H) : Set (TimeGroup L.G) :=
  U ×ˢ (Subtype.val '' (L.q ⁻¹' V))

lemma sway_harbor (F : Score L) {ε} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 1, ∃ V ∈ 𝓝 1, ∀ y ∈ harbor U V, sway F y < ε := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp ((sway_near F) (gt_mem_nhds hε))
  have ht := L.open_q.image_mem_nhds ((continuous_subtype_val.tendsto (1:L.A)) hV)
  rw [map_one] at ht
  refine ⟨_,hU,_,ht,?_⟩
  rintro ⟨t,x⟩ ⟨ht,a,⟨b,hb,e⟩,rfl : _ = x⟩
  rw [← sway_own F e]
  exact h (a := (t,b)) ⟨ht,hb⟩

def slab (L : Lab) (a : ℝ) : Set (TimeGroup L.G) :=
  (toAdd ⁻¹' Icc (-a) a) ×ˢ univ

lemma slab_compact (L : Lab) (a) : IsCompact (slab L a) :=
  IsCompact.prod (isCompact_Icc (α := ℝ)) isCompact_univ

def Slim (F : Score L) (a : ℝ) : Prop := support (⇑F) ⊆ slab L a

lemma slim (F : Score L) : ∃ a, Slim F a :=
  (low F).imp fun _ h _ e => ⟨h _ e,mem_univ _⟩

lemma Slim.mul {a b} (hf : Slim F a) (hg : Slim G b) : Slim (F*G) (a+b) := by
  intro p hp
  rw [Score.coe_mul] at hp
  obtain ⟨x,hx,y,hy,rfl⟩ := support_mulConv _ _ _ hp
  obtain ⟨h₁,h₂⟩ := (hf hx).1
  obtain ⟨h₃,h₄⟩ := (hg hy).1
  exact ⟨⟨by rw [neg_add]; exact add_le_add h₁ h₃,add_le_add h₂ h₄⟩,mem_univ _⟩

def FindsDew (P : Score L → Prop) : Prop :=
  ∀ U ∈ 𝓝 1, ∀ V ∈ 𝓝 1, ∀ δ > 0,
    ∃ G, P G ∧ Dew G ∧ Slim G 1 ∧ ∀ y ∉ harbor U V, ‖G y‖ ≤ δ

lemma FindsDew.small {P : Score L → Prop} (h : FindsDew P) (F : Score L)
    {ε} (hε : 0 < ε) :
    ∃ G, P G ∧ Dew G ∧ Slim G 1 ∧ ink (F*G-F) < ε := by
  let μ := kappa L.G
  let fee := (slab L 1).indicator (fun _ => 2*ink F)
  have hfee : Integrable fee μ :=
    (IsSignal.indicator_const _ (slab_compact ..).measurableSet (slab_compact ..).closure).integrable
  let c := ∫ y, fee y ∂μ
  have ht : Tendsto (fun δ : ℝ => δ*c) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).mul_const c)
  obtain ⟨δ,hδ,hδ'⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  change 0 < δ at hδ
  change δ*c < ε/2 at hδ'
  obtain ⟨U,hU,V,hV,hsmall⟩ := sway_harbor F (half_pos hε)
  obtain ⟨G,hp,hg,hs,htail⟩ := h U hU V hV δ hδ
  refine ⟨G,hp,hg,hs,(sway_ink hg F).trans_lt ?_⟩
  have hi : Integrable (fun y => ε/2 * ‖G y‖) μ :=
    G.signal.integrable.norm.const_mul _
  calc
    _ ≤ ∫ y, ε/2 * ‖G y‖ + δ * fee y ∂μ := by
      refine integral_mono_of_nonneg
        (Eventually.of_forall fun _ => mul_nonneg (sway_nonneg ..) (norm_nonneg _))
        (hi.add (hfee.const_mul _)) (Eventually.of_forall fun y => ?_)
      have hn : 0 ≤ 2*ink F := mul_nonneg (by norm_num) (ink_nonneg F)
      have hn' : 0 ≤ δ * fee y := mul_nonneg hδ.le (indicator_nonneg (fun _ _ => hn) _)
      by_cases hy : y ∈ harbor U V
      · exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (hsmall y hy).le (norm_nonneg _)) hn'
      refine le_add_of_nonneg_of_le (by positivity) ?_
      by_cases e : G y = 0
      · simpa [e] using hn'
      rw [mul_comm δ,show fee y = _ from indicator_of_mem (hs e) _]
      exact mul_le_mul (sway_bound ..) (htail y hy) (norm_nonneg _) hn
    _ < ε := by
      rw [integral_add hi (hfee.const_mul _), integral_const_mul,integral_const_mul,
        show (∫ y, ‖G y‖ ∂μ) = 1 from hg.ink_one]
      linarith

/-- A probability that approximate-fixes F, with both error and radius controlled. -/
structure NearFix (F G : Score L) (ε n : ℝ) : Prop extends Dew G where
  slim : Slim G n
  error : ink (F*G-F) < n*ε

lemma NearFix.mul {H : Score L} {ε m n}
    (h : NearFix F G ε m) (k : NearFix F H ε n) :
    NearFix F (G*H) ε (m+n) where
  toDew := h.toDew.mul k.toDew
  slim := h.slim.mul k.slim
  error := by
    rw [←mul_assoc, show F*G*H-F = (F*G-F)*H + (F*H-F) by rw [sub_mul]; abel,add_mul]
    refine (ink_add ..).trans_lt (add_lt_add ((ink_mul ..).trans_lt ?_) k.error)
    simpa [k.ink_one] using h.error

lemma FindsDew.near {P : Score L → Prop} (h : FindsDew P) (F)
    {ε} (hε : 0 < ε) : ∃ G, P G ∧ NearFix F G ε 1 := by
  obtain ⟨G,hp,hg,hs,he⟩ := h.small F hε
  exact ⟨G,hp,hg,hs,by simpa⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

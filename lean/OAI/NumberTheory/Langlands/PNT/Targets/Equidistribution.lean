module

public import OAI.NumberTheory.Langlands.PNT.Targets.Estimates
public import Mathlib.Analysis.Complex.Circle
import all OAI.NumberTheory.Langlands.PNT.Vague
import all OAI.NumberTheory.Langlands.PNT.Net.PicardProof
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.Langlands.PNT.Operations

/-!
# Net: vague convergence

For a compact test on the product, approximate from above on short intervals
by finite linear combinations of characters in the Picard coordinate; the
interval test for each such function is covered by the prime theorem with its
Haar integral as main coefficient. (Use real parts for the comparisons.)
Then add the intervals.

We reuse the Stone-Weierstrass calculation from PicardProof, and the interval
induction principle from Vague.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.Targets

open Langlands

open _root_.Filter Topology _root_.MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

open Set

section
variable [HeckePNT] (split : ∀ x, IdeleClass.modulus F (IdeleClass.split F x) = x)
include split

-- The character calculation within PicardProof; repeated to avoid editing that proof.
open Net in
private lemma wave_prime (χ : PicZero F →ₜ* Circle) :
    HasPNT (ideals F) (fun v => Net.wave χ (PicZero.prime v)) (if χ = 1 then 1 else 0) := by
  let inc : Circle →ₜ* ℂˣ := ⟨Circle.toUnits,
    Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val⟩
  let ψ : HeckeChar F := inc.comp (χ.comp (PicZero.mk F))
  have hu : ψ.IsUnitary := fun x => Circle.norm_coe _
  have hp (h : ψ.IsNormPow) : ψ = 1 := by
    obtain ⟨z,h⟩ := h
    refine ContinuousMonoidHom.ext fun x => ?_
    let t := IdeleClass.modulus F x
    have e : ψ x = ψ (IdeleClass.split F t) := by
      apply Units.ext
      rw [h, HeckeChar.coe_normPow, HeckeChar.coe_normPow, split]
    change ψ x = 1
    rw [e]
    change inc (χ (PicZero.mk F _)) = _
    rw [PicZero.mk_split, map_one, map_one]
  have trivial_iff : χ = 1 ↔ ψ = 1 := by
    constructor
    · intro h
      refine ContinuousMonoidHom.ext fun x => ?_
      change inc (χ _) = 1
      rw [h]
      exact map_one inc
    · intro h
      refine ContinuousMonoidHom.ext fun y => ?_
      obtain ⟨x,rfl⟩ := PicZero.mk_surjective F y
      apply Subtype.ext
      change (ψ x : ℂ) = 1
      rw [h]; rfl
  have val : (fun v => wave χ (PicZero.prime v)) = ψ.atPrime := by
    funext v
    have unram : (ψ.localComponent v.toPlace).Unramified := by
      intro x hx
      have hz : ordInt x.val = 0 := by
        rw [← WithTop.coe_eq_coe, coe_ordInt x.ne_zero]
        exact ord_eq_zero.mpr hx
      change inc (χ (PicZero.mk F (IdeleClass.single v.toPlace x))) = 1
      rw [PicZero.mk_single_finite, hz, zpow_zero, map_one, map_one]
    rw [HeckeChar.atPrime, unram.roots_eq, Multiset.sum_singleton]
    rfl
  simpa only [val, trivial_iff] using HeckePNT.character ψ hu hp

private lemma stamped_prime (neg : Bool) (χ : PicZero F →ₜ* Circle) :
    HasPNT (ideals F) (fun v => Net.wave χ (stamped neg v)) (if χ = 1 then 1 else 0) := by
  cases neg
  · exact wave_prime split χ
  · have e (v : FinPlace F) : Net.wave χ (stamped true v) = Net.wave (χ⁻¹) (PicZero.prime v) :=
      congrArg (fun z : Circle => (z : ℂ)) (map_inv χ (PicZero.prime v))
    simpa only [e, inv_eq_one] using wave_prime split χ⁻¹

end

section
variable {G : Type} [CommGroup G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (p : FinPlace F → G)
    (hp : ∀ χ : G →ₜ* Circle, HasPNT (ideals F) (fun v => Net.wave χ (p v))
      (if χ = 1 then 1 else 0))
    {S} (hs : S ∈ degreeOne F)

include sep hp hs in
private lemma major (f : C(G,ℝ)) (δ : ℝ) (hd : 0 < δ) :
    ∃ g : C(G,ℝ), (∀ x, f x + δ ≤ g x ∧ g x ≤ f x + 3 * δ) ∧
      HasPNT (ideals F) (fun v => if v ∈ S then g (p v) else 0) (∫ x, g x ∂μ) := by
  let h : C(G,ℂ) := ⟨fun x => ↑(f x + 2*δ), by fun_prop⟩
  obtain ⟨k,hk,dist⟩ := Metric.mem_closure_iff.mp (Net.closure sep h) δ hd
  let g : C(G,ℝ) := ⟨fun x => (k x).re, by fun_prop⟩
  refine ⟨g, ?_, restrict ?_ (fun v => g.norm_coe_le_norm _) hs⟩
  · intro x
    have h : |f x + 2*δ - g x| ≤ δ := by
      rw [dist_eq_norm] at dist
      exact (Complex.abs_re_le_norm _).trans (((h-k).norm_coe_le_norm x).trans dist.le)
    constructor <;> linarith [abs_le.mp h]
  · change HasPNT _ _ (∫ x, RCLike.re (k x) ∂μ)
    rw [integral_re]
    · exact (Net.prime μ p hp k hk).map Complex.reCLM
    exact k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def sample (S : Set (FinPlace F)) (f : ℝ × G → ℝ) (a b t : ℝ) : ℝ :=
  (ideals F).mass (fun v => if v ∈ S then f ((ideals F).L v - t, p v) else 0)
    (Ioc (t+a) (t+b))

variable {f : ℝ × G → ℝ} {a b : ℝ}
include sep hp hs

private lemma upper (hf : Continuous f) (hi : Integrable f (volume.prod μ))
    (hab : a < b) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in atTop, sample p S f a b t <
      ∫ x in a..b, (∫ y, f (x,y) ∂μ) + 5 * δ := by
  let r x := (∫ y, f (x,y) ∂μ) + 5 * δ
  have ir {x y} : IntervalIntegrable r volume x y :=
    hi.integral_prod_left.intervalIntegrable.add intervalIntegrable_const
  let u := (⟨f,hf⟩ : C(ℝ × G,ℝ)).curry
  obtain ⟨d, pos, near⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous
      u.continuous.continuousOn) δ hd
  refine HasPrimeLaw.interval_induction (fun x y => ∀ᶠ t in atTop,
    sample p S f x y t < ∫ z in x..y, r z) hab pos ?_ ?_
  · intro x y hx lt hy small
    obtain ⟨g, dom, pnt⟩ := major sep μ p hp hs (u x) δ hd
    have osc z (hz : z ∈ Icc x y) v : f (z,v) ≤ g v ∧ g v ≤ f (z,v) + 4 * δ := by
      obtain ⟨l,h⟩ := hz
      have c : |f (z,v) - u x v| ≤ δ :=
        (ContinuousMap.dist_le hd.le).mp (near z ⟨hx.trans l,h.trans hy⟩
          x ⟨hx,l.trans (h.trans hy)⟩
          (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr l)]; linarith)).le v
      constructor <;> linarith [abs_le.mp c, dom v]
    let m := ∫ v, g v ∂μ
    have less : (y-x)*m < ∫ z in x..y, r z := by
      calc
        _ < ∫ _ in x..y, m + δ := by
          rw [intervalIntegral.integral_const]
          exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hd) (sub_pos.mpr lt)
        _ ≤ _ := intervalIntegral.integral_mono_on lt.le intervalIntegrable_const ir (by
          intro z hz
          have igr (w : C(G,ℝ)) : Integrable w μ :=
            w.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have le : m ≤ (∫ v, u z v ∂μ) + 4 * δ := by
            simpa only [Pi.add_apply, integral_add (igr (u z)) (integrable_const (4 * δ)), integral_const,
              probReal_univ, one_smul] using
              integral_mono (igr g) ((igr (u z)).add (integrable_const (4 * δ)))
                (fun v => (osc z hz v).2)
          exact (add_le_add_left le δ).trans_eq (by unfold r; change _ = (∫ v, u z v ∂μ) + _; ring))
    filter_upwards [(pnt.mass_window x y (fun t => Ioc (t+x) (t+y))
      (fun _ => .Ioc (by gcongr))).eventually (gt_mem_nhds less)] with t h
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) h
    intro v hv
    obtain ⟨l,h⟩ := ((ideals F).mem_window bddAbove_Ioc).mp hv
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg ((ideals F).L_pos _).le ((ideals F).pos _).le)
    dsimp only
    split
    · exact (osc _ ⟨by linarith, by linarith⟩ _).1
    · exact le_rfl
  · intro x y z hx xy yz hz g h
    filter_upwards [g,h] with t gt ht
    have eq : Ioc (t+y) (t+z) = Ioc (t+x) (t+z) \ Ioc (t+x) (t+y) := by
      ext w
      simp only [mem_Ioc, Set.mem_sdiff]
      grind
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := y) ir ir]
    refine lt_of_eq_of_lt ?_ (add_lt_add gt ht)
    unfold sample
    rw [eq, Size.mass_sdiff _ _
      (Ioc_subset_Ioc le_rfl (by gcongr)) bddAbove_Ioc]
    abel

private lemma estimate (hf : Continuous f) (hi : Integrable f (volume.prod μ))
    (hab : a < b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, sample p S f a b t <
      (∫ x in a..b, ∫ y, f (x,y) ∂μ) + ε := by
  have pos := sub_pos.mpr hab
  have h := upper sep μ p hp hs hf hi hab (show 0 < ε/(b-a)/5 by positivity)
  rw [intervalIntegral.integral_add hi.integral_prod_left.intervalIntegrable
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul,
      show (b-a)*(5*(ε/(b-a)/5)) = ε by field_simp] at h
  exact h

private lemma window (hf : Continuous f) (hi : Integrable f (volume.prod μ))
    (hab : a < b) :
    Tendsto (sample p S f a b) atTop (𝓝 (∫ x in a..b, ∫ y, f (x,y) ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [estimate sep μ p hp hs hf hi hab he, estimate sep μ p hp hs
    (f := fun x => -f x) hf.neg hi.neg hab he] with t h g
  have neg : sample p S (fun x => -f x) a b t = -sample p S f a b t := by
    simp [sample, Size.mass, ← Finset.sum_neg_distrib, mul_ite]
    refine Finset.sum_congr rfl fun v _ => ?_
    split <;> simp
  simp only [neg, integral_neg, intervalIntegral.integral_neg] at g
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma vague :
    Vague (fun t v => (Real.log v.q - t, p v))
      (fun v => if v ∈ S then (1:ℝ) else 0) (volume.prod μ) 1 := by
  intro f hf hc val
  have hi : Integrable f (volume.prod μ) := hf.integrable_of_hasCompactSupport hc
  obtain ⟨a,b,hab,zero⟩ : ∃ a b : ℝ, a < b ∧ ∀ x ∉ Ioc a b, ∀ y, f (x,y) = 0 := by
    have h := hc.image continuous_fst
    obtain ⟨l, hl⟩ := h.bddBelow
    obtain ⟨r, hr⟩ := h.bddAbove
    have lt := sub_lt_self l one_pos
    refine ⟨_, _, lt.trans_le (le_max_left _ r), fun x hx y => ?_⟩
    by_contra ne
    have mem : x ∈ Prod.fst '' tsupport f := ⟨(x,y), subset_closure ne, rfl⟩
    exact hx ⟨lt.trans_le (hl mem), (hr mem).trans (le_max_right ..)⟩
  let W t := (ideals F).window (Ioc (t+a) (t+b))
  have off t v (hv : v ∉ W t) : val t v = 0 := by
    unfold val
    dsimp only
    rw [zero _ _, mul_zero, zero_smul]
    rintro ⟨g,h⟩
    refine hv (((ideals F).mem_window bddAbove_Ioc).mpr ?_)
    change Real.log v.q ∈ _
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun t => (W t).finite_toSet.subset (fun v ne =>
    by_contra fun h => ne (off t v h)), hi, ?_⟩
  have out x (hx : x ∉ Ioc a b) : ∫ y, f (x,y) ∂μ = 0 := by simp [zero x hx]
  rw [smul_eq_mul, mul_one, integral_prod f hi,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero out,
    ← intervalIntegral.integral_of_le hab.le]
  refine (window sep μ p hp hs hf hi hab).congr fun t => ?_
  rw [tsum_eq_sum (off t)]
  simp [sample, Size.mass, val, mul_ite, W]

end

public theorem net [HeckePNT] [IsGalois ℚ F]
    [CompactSpace (PicZero F)] [T2Space (PicZero F)] [BorelSpace (PicZero F)]
    (neg : Bool) (μ : Measure (PicZero F)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (sep : ∀ x y : PicZero F, x ≠ y → ∃ χ : PicZero F →ₜ* Circle, χ x ≠ χ y)
    (split : ∀ x, IdeleClass.modulus F (IdeleClass.split F x) = x) :
    Vague (fun t v => (Real.log v.q - t, stamped neg v))
      (fun v => if Split F v.p then (1 : ℝ) else 0) (volume.prod μ) 1 := by
  exact vague sep μ _ (stamped_prime split neg)
    (S := {v | Split F v.p}) split_degreeOne

end OAI.NumberTheory.Langlands.PNT.Targets

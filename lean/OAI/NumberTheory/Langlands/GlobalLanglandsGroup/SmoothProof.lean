module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Smooth
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPlaced.Placed
public import OAI.NumberTheory.Langlands.PrimeHorizon.Horizon
import OAI.NumberTheory.Langlands.ModeIrred
import OAI.NumberTheory.Langlands.AverageParam
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsInduction
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.URep.URepBasic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth-window detection from the prime horizon

On expanding into irreducibles there is only a finite list of frequencies.
Choose a test to kill all nonzero frequencies on this list.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Analysis.Langlands MeasureTheory.Langlands

open _root_.Filter Topology _root_.MeasureTheory Multiplicative
open scoped ContDiff

private def wave (t x : ℝ) := timeChar t (ofAdd x)

private lemma cont_wave (t : ℝ) : Continuous (wave t) :=
  (timeChar t).continuous

private def amplitude (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x, f x * wave t x

private lemma amplitude_pair {f : ℝ → ℂ} (hc : Continuous f) (hk : HasCompactSupport f)
    (t y : ℝ) :
    amplitude (fun x ↦ (f x + f (x - y)) * (1/2)) t =
    amplitude f t * ((1 + wave t y) * (1/2)) := by
  have hi : Integrable (fun x ↦ f x * wave t x) :=
    (hc.mul (cont_wave t)).integrable_of_hasCompactSupport hk.mul_right
  have hiy : Integrable (fun x ↦ f (x - y) * wave t x) :=
    ((hc.comp (continuous_id.sub continuous_const)).mul (cont_wave t))
      |>.integrable_of_hasCompactSupport (hk.comp_homeomorph (Homeomorph.subRight y)).mul_right
  have e : (∫ x, f (x - y) * wave t x) = amplitude f t * wave t y := by
    rw [← integral_add_right_eq_self _ y, amplitude, ← integral_mul_const]
    simp [wave, ← mul_assoc]
  unfold amplitude
  simp_rw [mul_right_comm _ (1/2 : ℂ) (wave t _), integral_mul_const, add_mul]
  rw [integral_add hi hiy, e, amplitude]
  ring

private lemma choose_f (S : Finset ℝ) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ amplitude f 0 = 1 ∧
      ∀ t ∈ S, t ≠ 0 → amplitude f t = 0 := by
  induction S using Finset.induction with
  | empty =>
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    refine ⟨_, Complex.ofRealCLM.contDiff.comp (b.contDiff_normed (μ := volume)),
      b.hasCompactSupport_normed.comp_left (map_zero _), ?_, by simp⟩
    simp [amplitude, wave, integral_complex_ofReal, b.integral_normed]
  | @insert a S _ ih =>
    obtain ⟨f, hc, hk, h0, ha⟩ := ih
    let y := Real.pi / a
    refine ⟨_, (hc.add (hc.comp (contDiff_id.sub (contDiff_const (c := y))))).mul
      (contDiff_const (c := (1/2 : ℂ))), ?_, ?_, ?_⟩
    · exact (hk.add (hk.comp_homeomorph (Homeomorph.subRight y))).mul_right
    · exact (amplitude_pair hc.continuous hk 0 y).trans (by norm_num [h0, wave])
    · intro t ht ht0
      refine (amplitude_pair hc.continuous hk t y).trans ?_
      rcases Finset.mem_insert.mp ht with rfl | h
      · have hw : wave t y = -1 := by
          simp only [wave, timeChar_apply, toAdd_ofAdd, y, Complex.ofReal_div]
          convert Complex.exp_pi_mul_I using 2
          have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
          field_simp
        simp [hw]
      · simp [ha t h ht0]

private abbrev mult {G : Type} [Group G] [TopologicalSpace G] (x : URep.Class G) : ℂ :=
  URep.Class.homDim 1 x

section

variable {G : Type} [Group G] [TopologicalSpace G]

private lemma mult_irr (x : UDual G) [Decidable (x = 1)] :
    mult x.val = if x = 1 then 1 else 0 := by
  rw [mult, ← UDual.val_one, ← URep.Class.mult, URep.Class.mult_val]
  split <;> simp

set_option backward.isDefEq.respectTransparency.types false in
private lemma irred_one (p : TimeMode G) :
    p.irred = 1 ↔ p.1 = 1 ∧ p.2 = 0 := by
  let q : TimeMode G := (1, 0)
  have h : q.irred = 1 := by
    apply UDual.char_injective
    ext z : 1
    simp [TimeMode.irred_char, TimeMode.char_apply, q]
  rw [← h, TimeMode.irred_inj]
  exact ⟨by rintro rfl; exact ⟨rfl,rfl⟩, fun ⟨a,b⟩ ↦ TimeMode.ext a b⟩

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma integral_char (x : URep.Class G) :
    ∫ k, x.char k ∂haarProb G = mult x := by
  simpa [mult, ← URep.Class.homDim_toParam 1 x] using x.toParam.integral_char

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [PrimeHorizon K]
  [HasLoc K] [LocPlaced K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {f : ℝ → ℂ}

private lemma phased (p : TimeMode (KF K ι)) (hc : Continuous f) (hk : HasCompactSupport f) :
    Tendsto (fun t ↦ wave (-p.2) (-t) * primeSum f (fun v ↦ p.char (aFrob K ι v)) t)
      atTop (𝓝 (amplitude f (-p.2) * mult p.1.val)) := by
  let g (z : ZF K ι) := f z.1.toAdd * p.char z
  have gc : Continuous g := (hc.comp continuous_fst).mul p.urep.continuous_char
  have gk : HasCompactSupport g := by
    have h : HasCompactSupport (fun x : Multiplicative ℝ ↦ f x.toAdd) := hk
    refine .intro (h.prod isCompact_univ) fun z hz ↦ ?_
    have he : f z.1.toAdd = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hz ⟨hm,trivial⟩)
    exact mul_eq_zero_of_left he _
  have gq (x y) : g (x * y * x⁻¹) = g y := by
    change f _ * p.urep.char _ = _
    rw [URep.char_conj]
    simp [g]
  have L := PrimeHorizon.tendsto ι univ_mem (aFrob K ι)
    (fun v _ ↦ LocPlaced.aFrob_mem _ v) g gc gk gq
  have e : (∫ z, g z ∂TimeGroup.kappa (KF K ι)) = amplitude f (-p.2) * mult p.1.val := by
    simp_rw [g, TimeMode.char_apply, ← mul_assoc]
    rw [← integral_char]
    exact integral_prod_mul (fun t ↦ f t.toAdd * timeChar (-p.2) t) p.1.char
  rw [e] at L
  refine L.congr fun t ↦ ?_
  refine (tsum_univ (fun v ↦ (Real.log v.q / v.q) • g ((ofAdd (-t), 1) * aFrob K ι v))).trans ?_
  rw [primeSum, ← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  have h : (aFrob K ι v).1.toAdd = Real.log v.q := (LocPlaced.aFrob_mem ι v).1
  simp only [g, TimeMode.char_apply, wave, Prod.fst_mul, Prod.snd_mul,
    toAdd_mul, toAdd_ofAdd, map_mul, one_mul, h, neg_add_eq_sub,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

private lemma simple_limit (p : TimeMode (KF K ι)) (hc : Continuous f)
    (hk : HasCompactSupport f) (h0 : amplitude f 0 = 1)
    (h : -p.2 ≠ 0 → amplitude f (-p.2) = 0) :
    Tendsto (primeSum f (fun v ↦ p.irred.char (aFrob K ι v))) atTop (𝓝 (mult p.irred.val)) := by
  classical
  rw [p.irred_char, mult_irr, irred_one]
  have L := phased p hc hk
  by_cases ht : p.2 = 0
  · simpa [wave, ht, h0, mult_irr] using L
  · rw [ite_eq_right (fun h ↦ ht h.2), tendsto_zero_iff_norm_tendsto_zero]
    rw [h (neg_ne_zero.mpr ht), zero_mul, tendsto_zero_iff_norm_tendsto_zero] at L
    simpa [wave] using L

private lemma limit (x : URep.Class (ZF K ι)) :
    ∃ s : Finset ℝ, ∀ f : ℝ → ℂ, Continuous f → HasCompactSupport f → amplitude f 0 = 1 →
      (∀ t ∈ s, t ≠ 0 → amplitude f t = 0) →
      Tendsto (primeSum f (fun v ↦ x.char (aFrob K ι v))) atTop (𝓝 (mult x)) := by
  induction x using URep.Class.induction with
  | zero =>
    refine ⟨∅, fun f _ _ _ _ ↦ ?_⟩
    change Tendsto (fun t ↦ primeSum _ _ t) _ _
    simp [primeSum, mult]
  | step u y ih =>
    obtain ⟨p, rfl⟩ := TimeMode.irred_surjective u
    obtain ⟨s, hs⟩ := ih
    refine ⟨insert (-p.2) s, fun f hc hk h0 h ↦ ?_⟩
    rw [mult, URep.Class.homDim_add_right, Nat.cast_add]
    have a := simple_limit p hc hk h0 (h _ (Finset.mem_insert_self ..))
    have b := hs f hc hk h0 (fun t ht ↦ h _ (Finset.mem_insert_of_mem ht))
    refine (a.add b).congr fun t ↦ ?_
    simp only [URep.Class.char_add, Pi.add_apply, primeSum_add hk]

variable (K) in
public theorem locSmoothSM1 : LocSmoothSM1 K where
  exists_window {F} _ _ {ι S} hS := by
    choose s hs using limit (K := K) (ι := ι)
    obtain ⟨f,hc,hk,h0,h⟩ := choose_f (hS.toFinset.biUnion s)
    refine ⟨f,hc,hk, fun x hx ↦ hs x f hc.continuous hk h0 (fun t ht ↦ h t ?_)⟩
    exact Finset.mem_biUnion.mpr ⟨x, hS.mem_toFinset.mpr hx, ht⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

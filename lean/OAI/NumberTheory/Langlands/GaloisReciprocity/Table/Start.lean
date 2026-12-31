module
import OAI.Combinatorics.Langlands.GapSup

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Charge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bell
import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Starting rate bound via peak tail
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Combinatorics.Langlands

open ProbabilityTheory MeasureTheory Set Filter
open Real (exp)

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

variable {F : Score L} {v : ℝ}

section
variable (unit : rk (⊤ : L) = 1)
include unit

theorem Bell.ge (h : Bell F v) (a : ℝ) :
    rk (F.ge a) = (gaussianReal 0 v.toNNReal).real (Ici a) := by
  rw [← F.isLaw.2 a, h.2, unit, ENNReal.ofReal_one, one_smul]

theorem Bell.upper (h : Bell F v) (a : ℝ) :
    rk (F.ge a) ≤ exp (-a + v/2) := by
  rw [h.ge unit]
  have hc := measure_ge_le_exp_mul_mgf (X:=id) (μ:=gaussianReal 0 v.toNNReal)
    a zero_le_one (integrable_exp_mul_gaussianReal 1)
  rw [mgf_id_gaussianReal] at hc
  rw [Real.exp_add]
  simpa [Ici, Real.coe_toNNReal _ h.1] using hc

theorem Bell.lower (h : Bell F v) (hv : 0 < v)
    (a : ℝ) (ha : 0 ≤ a) (hw : √(2*Real.pi*v) ≤ v-a) :
    exp (-(v/2)) ≤ rk (F.ge a) := by
  let u := √(2*Real.pi*v)
  have hu : 0 < u := by unfold u; positivity
  have wa : a ≤ v := by linarith
  rw [h.ge unit]
  refine le_trans ?_ (measureReal_mono (show Icc a v ⊆ Ici a from Icc_subset_Ici_self))
  rw [Measure.real_def, gaussianReal_apply_eq_integral _ (by positivity), ENNReal.toReal_ofReal']
  apply le_max_of_le_left

  calc
    _ = u * (u⁻¹ * exp (-(v/2))) := by rw [mul_inv_cancel_left₀ hu.ne']
    _ ≤ (v-a) * (u⁻¹ * exp (-(v/2))) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = ∫ _x : ℝ in (Icc a v), u⁻¹ * exp (-(v/2)) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le wa]
    _ ≤ _ := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_gaussianPDFReal ..).integrableOn
        measurableSet_Icc ?_
      rintro x ⟨hx,hx'⟩
      rw [gaussianPDFReal,Real.coe_toNNReal _ hv.le, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg_of_nonneg hu.le)
      apply Real.exp_le_exp.mpr
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_le_sq₀ (by linarith : 0 ≤ x) hv.le |>.mpr hx']

end

omit [CutOK L] in
theorem gap_many {ι : Type} [Finite ι] (p : L) (x : ι → L) (e : ℝ)
    (h : ∀ i, gap p (x i) ≤ e) : gap p (⨅ i, x i) ≤ Nat.card ι * e := by
  classical
  let := Fintype.ofFinite ι
  suffices hs : ∀ s : Finset ι, gap p (s.inf x) ≤ s.card * e by
    simpa [Nat.card_eq_fintype_card, Finset.inf_eq_iInf] using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.inf_insert, Finset.card_insert_of_notMem hi, Nat.cast_add_one,
      add_mul, one_mul, add_comm]
    exact (gap_inf₂_right ..).trans (add_le_add (h _) ih)

private theorem miss (unit : rk (⊤ : L) = 1) {B : Biscore L}
    (h : B.Respects F) {ε q m l : ℝ} (he : 0 < ε) (hq : 0 ≤ q) (hl : l ≤ 2)
    (var : ∀ s : ℝ, 0 ≤ s →
      Bell (F + B.neg.scale s) (v + (s^2*l - 2*s*m)*q)) :
    gap (F.ge (v - ε^2/8*q)) (B.pos.ge (m*q - ε*q)) ≤
      exp (-(v/2)) * exp (-(ε^2/8*q)) := by
  set a := v - ε^2/8*q
  set b := m*q - ε*q
  set s := ε/2
  have hs : 0 < s := by unfold s; positivity
  have loss : gap (F.ge a) (B.pos.ge b) ≤ rk (F.ge a ⊓ B.neg.gt (-b)) := by
    unfold gap
    have h' := h a b
    rw [sub_le_iff_le_add', ← rk_sup_add_rk_inf, h']
    exact le_add_of_nonneg_right (rk_nonneg _)
  have vcut : B.neg.gt (-b) ≤ (B.neg.scale s).ge (-b*s) := by
    rw [B.neg.ge_scale hs, mul_div_cancel_right₀ _ hs.ne']
    exact B.neg.gt_le_ge _
  rw [← Real.exp_add]
  refine loss.trans ((rk_mono (earn inf_le_left (inf_le_right.trans vcut))).trans
    (((var _ hs.le).upper unit _).trans (Real.exp_le_exp.mpr ?_)))
  dsimp [a,b,s]
  nlinarith [mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg ε) hq)]

namespace Chamber
variable {R : Type} [CommRing R] [Finite R] [Nontrivial R] {k : ℕ}
variable {C : Chamber R k L} {r q ε : ℝ}

/-- Number of tests (crude). -/
def count (R : Type) [CommRing R] (k : ℕ) : ℝ := 2 * Nat.card (Block R k) + 2

def start (C : Chamber R k L) (r q ε : ℝ) : L :=
  C.peak.ge ((r+2)*q - ε^2/8*q)

theorem start_gap (unit : rk (⊤ : L) = 1) (h : C.Sound r q) (g : C.Seed r q)
    (he : 0 < ε) (hq : 0 ≤ q) :
    gap (C.start r q ε) (C.test q 0 (ε*q)) ≤
      count R k * (exp (-((r+2)*q/2)) * exp (-(ε^2/8*q))) := by
  let cost := exp (-((r+2)*q/2)) * exp (-(ε^2/8*q))
  have hn : 0 ≤ cost := by unfold cost; positivity
  have hp : gap (C.start r q ε) (C.pivot q (ε*q)) ≤ Nat.card (Block R k) * (cost+cost) := by
    have : Finite (Block R k) := Finite.of_injective _ SetLike.coe_injective
    refine gap_many _ _ _ fun A => ?_
    by_cases ha : A ≤ block {.z,.j}
    swap
    · simp [ha,gap]
      exact hn
    simp only [ha,iInf_true]
    have hl : spanLen A ≤ 2 := (spanLen_mono ha).trans_eq len_pivots
    have hr := (h.H_comm A).symm.1.add (h.block_comm ha).symm.1
    refine (gap_inf₂_right ..).trans (add_le_add ?_ ?_)

    · refine miss unit hr he hq hl (fun s hs => ?_)
      rw [← sub_mul, ← add_mul]
      exact g.cold ha hs
    · rw [cold, ← neg_mul]
      refine miss unit hr.flip he hq hl (fun s hs => ?_)
      rw [mul_neg, sub_neg_eq_add, ← add_mul, ← add_mul]
      exact g.hot ha hs

  change _ ≤ count R k * cost
  rw [show count R k * cost = Nat.card (Block R k) * (cost+cost) + Nat.card Bool * cost by
    norm_num [count,Nat.card_eq_fintype_card]; ring]
  refine (gap_inf₂_right ..).trans (add_le_add hp (gap_many _ _ _ fun i => ?_))
  have := miss unit (g.respects i) he hq (m:=1) (v:=(r+2)*q) (show (1:ℝ) ≤ 2 by norm_num)
  rw [one_mul] at this
  apply this
  intro s hs
  rw [h.D_pole, ← sub_mul, ← add_mul, ← spanLen_axis (.z : Pen k) (R:=R)]
  exact g.cold (block_mono (by simp)) hs

theorem start_large (R : Type) [CommRing R] (k : ℕ) {r ε : ℝ}
    (hr : 0 ≤ r) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ q in atTop, ∀ {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
      (C : Chamber R k L) (_ : rk (⊤ : L) = 1), C.Seed r q →
      exp (-((r+2)*q/2)) ≤ rk (C.start r q ε) := by
  let a := ε^2/8
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ r+2 := by unfold a; nlinarith
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop (2*Real.pi*(r+2)/a^2)] with q hq hq'
  rw [div_le_iff₀ (by positivity)] at hq'
  intro L _ _ _ C unit h
  apply h.bell.lower unit (by positivity)
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right ha' hq.le)
  · rw [sub_sub_cancel]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · change _ ≤ (a*q)^2
      linarith [mul_le_mul_of_nonneg_right hq' hq.le]

end Chamber

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table

module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Arena
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Capacity
public import OAI.NumberTheory.Langlands.Bose.Scalar.Pressure
public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.API
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison
import OAI.NumberTheory.Langlands.Lipschitz

/-!
# Occupancy and pressure estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

open Filter Topology Tensor Tensor.Penalty

namespace Stencil

variable {J : Job} (P : Stencil J)

variable {P}

namespace Rig

variable (g : Rig P)
variable {s : Spot} {b : ℝ}


def rootTap : AffineEnd Space := (0,g.root)

/-- Perturb coupon fees by v. -/
def adjust (b : ℝ) (v : g.Leg s → ℝ) (i : g.Leg s) : AffineEnd Space :=
  (g.site s i,(g.coupon s i).2 + b*v i)

def excess (b) (v : g.Leg s → ℝ) (z) :=
  Scalar.peak g.rootTap (g.adjust b v) z - aff g.rootTap z

lemma excess_le {v : g.Leg s → ℝ} {z c} :
    g.excess b v z ≤ c ↔ 0 ≤ c ∧
      ∀ i, aff (g.coupon s i) z - g.root + b*v i ≤ c := by
  rw [excess,sub_le_iff_le_add,Scalar.peak_le_iff,iff_comm]
  simp only [aff, rootTap, inner_zero_left,zero_add, adjust,site,
    le_add_iff_nonneg_left]
  congr! 2 with i
  constructor <;> intro h <;> linarith

lemma flat (hs : J.Fit s) (c z) :
    g.excess b (fun _ : g.Leg s => c) z = max 0 (g.poly s z - g.root + b*c) := by
  refine le_antisymm ((g.excess_le).mpr ⟨le_max_left ..,fun i => le_max_of_le_right
    (add_le_add (sub_le_sub (g.coupon_le hs i z) le_rfl) le_rfl)⟩) ?_

  obtain ⟨i,h⟩ := g.le_coupon hs z
  exact max_le (g.excess_le.mp le_rfl).1 ((add_le_add (sub_le_sub h le_rfl) le_rfl).trans
    (((g.excess_le (v := fun _ => c)).mp le_rfl).2 i))


lemma pay_share (hs : J.Leaf s) (hb : 0 < b) {v : g.Leg s → ℝ} (hv : 0 ≤ v) (z) :
    g.excess b (0 : g.Leg s → ℝ) z + ∑ l, b*g.share s l z * v (.inl l) ≤ g.excess b v z := by
  by_cases h : ∀ l, g.share s l z = 0
  · simp only [h,mul_zero,zero_mul, Finset.sum_const_zero,add_zero]
    rw [g.excess_le]
    obtain ⟨u,w⟩ := g.excess_le.mp (le_refl (g.excess b v z))
    exact ⟨u,fun i => (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv i) hb.le)).trans (w i)⟩
  obtain ⟨l,hl⟩ := not_forall.mp h
  rw [Finset.sum_eq_single l]
  · apply le_trans _ ((g.excess_le.mp le_rfl).2 (.inl l))
    rw [show (0 : g.Leg s → ℝ) = (fun _ => (0 : ℝ)) from rfl,g.flat hs.toFit,mul_zero,add_zero]
    have big := g.share_win hs hl
    exact add_le_add (max_le (sub_nonneg.mpr ((le_max_left ..).trans big))
      (sub_le_sub ((le_max_right ..).trans big) le_rfl))
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hb.le (P.hit_le hs.toFit l _)) (hv _))
  · intro i _ ne
    rw [show g.share s i z = 0 from by_contra fun h => ne (P.hit_unique h hl),mul_zero,zero_mul]
  · simp


def outerZone (s) := {z | g.poly s z < g.root/2}ᶜ
def bound (s) := liquid3.real (g.outerZone s)
def bump (b) := (g.root/2)/b
def feeOK (b) (v : g.Leg s → ℝ) := ∀ i, b * v i < g.root

lemma bump_pos (hb : 0 < b) : 0 < g.bump b :=
  div_pos (half_pos g.root_pos) hb

lemma zero_ok (s) : g.feeOK b (0 : g.Leg s → ℝ) :=
  fun _ => by simpa using g.root_pos

lemma bump_ok (hb : 0 < b) (s) : g.feeOK b (fun _ : g.Leg s => g.bump b) :=
  fun _ => by rw [bump,mul_div_cancel₀ _ hb.ne']; exact half_lt_self g.root_pos

lemma near_ok (b s) : ∀ᶠ v : g.Leg s → ℝ in 𝓝 0, g.feeOK b v := by
  unfold feeOK
  rw [eventually_all]
  intro i
  exact (continuous_const.mul (continuous_apply i)).continuousAt.eventually
    (gt_mem_nhds (g.zero_ok _ i))

def ordinaryReal (b s) := ∫ z, g.excess b (0 : g.Leg s → ℝ) z ∂(beta b)

variable {K : Type} [Field K] [SheetAPI] [ScalarAPI]
  {p : Price Space K} {τ : Tariff K} (hp : p.MetricLaw τ) (hsd : τ.side = 0)
  (hb : 0 < b)

include hp hsd hb

lemma cost_adjust (hs : J.Fit s) {v : g.Leg s → ℝ} (hv : g.feeOK b v) :
    Integrable (g.excess b v) (beta b) ∧

    Amplify.cost p 0 (g.site s) (g.rootFee b) (g.fee b s + v) =
      ↑(∫ z, g.excess b v z ∂(beta b)) := by
  have e (i) : (g.adjust b v i).2 < g.rootTap.2 :=
    (add_le_of_nonpos_left (g.coupon_nonpos hs i)).trans_lt (hv i)
  constructor
  · exact (ScalarAPI.law hp.toLaw hsd id hp.gap_eq hb _ _ e g.rootTap).integrable_without
  refine Eq.trans ?_ (Scalar.pressure hp.toLaw id b _ _ hsd hp.gap_eq hb e)
  unfold Amplify.cost
  congr 2
  · funext k
    rw [rootFee,neg_div,neg_mul]; rfl
  · funext i k
    simp [adjust, fee,add_div,mul_div_cancel_left₀ _ hb.ne']

lemma ordinary_eq (hs : J.Fit s) :
    g.ordinary b p s = ↑(g.ordinaryReal b s) := by
  have e := (g.cost_adjust hp hsd hb hs (g.zero_ok _)).2
  rw [add_zero] at e
  exact e


def rates (b : ℝ) (s : Spot) : g.Leg s → ℝ :=
  Sum.elim (fun l => b * ∫ z, g.share s l z ∂(beta b)) (fun _ => 0)

variable [BetaAPI]

lemma support (hs : J.Leaf s) {v : g.Leg s → ℝ} (hok : g.feeOK b v) (hv : 0 ≤ v) :
    ↑(g.ordinaryReal b s + ∑ i, g.rates b s i * v i) ≤
      Amplify.cost p 0 (g.site s) (g.rootFee b) (g.fee b s + v) := by
  obtain ⟨hv',e⟩ := g.cost_adjust hp hsd hb hs.toFit hok
  rw [e,EReal.coe_le_coe_iff,ordinaryReal,Fintype.sum_sum_type]
  simp only [rates, Sum.elim_inl, Sum.elim_inr,zero_mul, Finset.sum_const_zero,add_zero,
    ← integral_const_mul,← integral_mul_const]
  have h (l : P.Lane) : Integrable (fun z => b * g.share s l z * v (.inl l)) (beta b) :=
    (((g.share_integrable hs l).mono_measure (BetaAPI.le_liquid3 hb)).const_mul _).mul_const _
  have h0 := (g.cost_adjust hp hsd hb hs.toFit (g.zero_ok _)).1
  rw [← integral_finsetSum _ fun l _ => h l,← integral_add h0 (integrable_finsetSum _ fun l _ => h l)]
  exact integral_mono (h0.add (integrable_finsetSum _ fun l _ => h l)) hv' (g.pay_share hs hb hv)


lemma bump_le (hs : J.Fit s) :
    Amplify.cost p 0 (g.site s) (g.rootFee b) (g.fee b s + (fun _ => g.bump b)) ≤
      ↑(g.ordinaryReal b s + g.bound s * (g.root/2)) := by

  obtain ⟨hv,e⟩ := g.cost_adjust hp hsd hb hs (g.bump_ok hb _)
  have h0 := (g.cost_adjust hp hsd hb hs (g.zero_ok _)).1
  rw [e,EReal.coe_le_coe_iff,ordinaryReal,← sub_le_iff_le_add',← integral_sub hv h0]
  have op : IsOpen {z | g.poly s z < g.root/2} :=
    isOpen_lt (g.convex_poly hs).isPL.continuous continuous_const
  have hm : MeasurableSet (g.outerZone s) := op.measurableSet.compl
  have fin : liquid3 (g.outerZone s) ≠ ⊤ :=
    BetaAPI.finite (op.mem_nhds (by simp [g.poly0 hs,g.root_pos]))
  have hi : Integrable ((g.outerZone s).indicator fun _ => g.root/2) liquid3 :=
    (integrable_indicator_iff hm).mpr (integrableOn_const fin)
  rw [bound, ← smul_eq_mul, ← setIntegral_const,← integral_indicator hm]
  apply le_trans _ (integral_mono_measure (BetaAPI.le_liquid3 hb)
    (ae_of_all _ (indicator_nonneg (fun _ _ => (half_pos g.root_pos).le))) hi)
  refine integral_mono (hv.sub h0) (hi.mono_measure (BetaAPI.le_liquid3 hb)) (fun z => ?_)
  rw [show (0 : g.Leg s → ℝ) = fun _ => 0 from rfl,g.flat hs,g.flat hs,
    bump,mul_div_cancel₀ _ hb.ne', mul_zero,add_zero]
  by_cases hz : g.poly s z < g.root/2
  · rw [indicator_of_notMem (fun h : z ∈ g.outerZone s => h hz),max_eq_left (by linarith only [hz])]
    exact sub_nonpos.mpr (le_max_left ..)
  rw [indicator_of_mem (show z ∈ g.outerZone s from hz)]
  grind [g.root_pos]


def penalty (C b : ℝ) (s : Spot) :=
  Fintype.card (g.Leg s) * (C/b * Real.sqrt (g.bound s * b))

variable [Amplify.API] {C : ℝ}

lemma amplify (hs : J.Leaf s) (full : g.Full s b) (hC : 0 ≤ C) (loss : Loss τ (C/b))
    (f : g.Leg s → ℕ → ℝ) (hf : ∀ i, Amplify.Slow (f i)) :
    ∃ d, g.Ripe b s d ∧
      ↑(g.ordinaryReal b s + ∑ i, Amplify.geo (d i) (f i) - g.penalty C b s) ≤
        p.cost (Pressure.sheet 0 (g.site s) (g.rootScore b)
          (fun i k => g.basic b s i k + f i k)) := by
  have bump := g.bump_le hp hsd hb hs.toFit
  obtain ⟨d,hd,hr,h,w⟩ := Amplify.API.amplify hp.toLaw loss
    (x := 0) (y := g.site s) (A := g.rootFee b) (b := g.fee b s)
    (g.ordinary_eq hp hsd hb hs.toFit) ((g.near_ok b s).mono fun _ hv => g.support hp hsd hb hs hv)
    ⟨_, g.bump_pos hb, bump.trans_lt (EReal.coe_lt_top _)⟩
  have db (i) : d i ≤ g.bound s * b := by
    have all := EReal.coe_le_coe_iff.mp ((h _).trans bump)
    apply le_of_mul_le_mul_right _ (g.bump_pos hb)
    rw [mul_assoc, Rig.bump,mul_div_cancel₀ _ hb.ne']
    exact (Finset.single_le_sum (f := fun j => d j * g.bump b)
      (fun j _ => mul_nonneg (hd j) (g.bump_pos hb).le)
      (Finset.mem_univ i)).trans (le_of_add_le_add_left all)

  refine ⟨d,⟨hd,fun l => (full l).trans
    (mul_le_mul_of_nonneg_left (hr (.inl l)) hs.toFit.pos.le)⟩, le_trans ?_ (w f hf)⟩
  rw [EReal.coe_le_coe_iff, Finset.sum_sub_distrib, ← add_sub_assoc,
    sub_le_sub_iff_left,penalty,← Finset.card_univ,← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (db i)) (div_nonneg hC hb.le)


end Rig
end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
